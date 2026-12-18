import BitMachine

namespace Exchange.FixedCeiling.BitMachine

/-- The right field is not escaped. Thus consing a list of records
adds the cost of the head, not a factor of two on the tail. -/
def escape (x : Word) := x.flatMap fun b => [true,b]
def pack (x y : Word) := escape x ++ false::y

@[simp] theorem escape_size (x : Word) : (escape x).length = 2*x.length := by
  induction x with
  | nil => rfl
  | cons b x h =>
    change (true::b::escape x).length = _
    simp only [List.length_cons,h]; omega

@[simp] theorem pack_size (x y : Word) : (pack x y).length = 2*x.length+1+y.length := by
  simp only [pack,List.length_append,escape_size,List.length_cons]; omega

private def clear := Code.loop right popR
private def skipField := Code.loop one (popR ;; popR)
private def splitField := Code.loop one (popR ;; toLeft)
def second := skipField ;; popR
def first := pushL sep ;; splitField ;; popR ;; clear ;; rewindR ;; popL

variable (l : Tape) (x y : Word)

private theorem erase : Fast clear (l,bits x) (l,[]) (2*x.length+1) := by
  induction x with
  | nil => exact .stop rfl
  | cons a x h =>
    exact (Fast.more (b := right) rfl (dropR l (bits x) (.inl a)) h).weaken
      (by simp only [List.length_cons]; omega)

private theorem skip_field :
    Fast skipField (l,bits (pack x y)) (l,bits (false::y)) (3*x.length+1) := by
  induction x with
  | nil => exact .stop rfl
  | cons a x h =>
    exact (Fast.more (b := one) rfl
      ((dropR l (.inl a::bits (pack x y)) (.inl true)).seq (dropR ..)) h).weaken
      (by simp only [List.length_cons]; omega)

private theorem split_field :
    Fast splitField (l,bits (pack x y)) (bits x.reverse ++ l,bits (false::y)) (3*x.length+1) := by
  induction x generalizing l with
  | nil => exact .stop rfl
  | cons a x h =>
    rw [List.reverse_cons,bit_append,List.append_assoc]
    exact (Fast.more (b := one) rfl ((dropR l (.inl a::bits (pack x y)) (.inl true)).seq
      (crossL ..)) (h (.inl a::l))).weaken (by simp only [List.length_cons]; omega)

theorem first_run : Fast first (l,bits (pack x y)) (l,bits x) (6*(pack x y).length+6) := by
  have e := sweepR (sep::l) [] x.reverse rfl
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at e
  exact ((saveL l _ sep).seq ((split_field _ x y).seq ((dropR ..).seq
    ((erase _ y).seq (e.seq (dropL ..)))))).weaken (by rw [pack_size]; omega)

theorem second_run : Fast second (l,bits (pack x y)) (l,bits y) (3*(pack x y).length+2) :=
  ((skip_field l x y).seq (dropR ..)).weaken (by rw [pack_size]; omega)

/- Insert the next bit *under* the delimited left word by two sweeps.
Keeping a second copy above the separator duplicates the input; omitting
it exchanges the two arguments. No copying or indexing primitive. -/
private def insert (keep b : Bool) :=
  popR ;; pushR sep ;; rewindR ;; popL ;; pushL (.inl b) ;; pushL sep ;; rewindL ;;
  (if keep then popR ;; pushL (.inl b) else popR)

private def shuttle (keep : Bool) :=
  Code.loop right (.branch one (insert keep true) (insert keep false))

private def held (keep : Bool) (x a : Word) := if keep then x.reverse ++ a else a

private theorem insert_run (a : Word) (b keep : Bool) :
    Fast (insert keep b) (bits a ++ sep::l,bits (b::x))
      (bits (if keep then b::a else a) ++ sep::.inl b::l,bits x) (4*a.length+9) := by
  have t := sweepR (sep::l) (sep::bits x) a rfl
  have u := sweepL (sep::.inl b::l) (sep::bits x) a.reverse rfl
  rw [List.reverse_reverse,List.length_reverse] at u
  have v : Fast (if keep then popR ;; pushL (.inl b) else popR)
      (bits a ++ sep::.inl b::l,sep::bits x)
      (bits (if keep then b::a else a) ++ sep::.inl b::l,bits x) 2 := by
    cases keep
    · exact (dropR ..).weaken (by decide)
    · exact (dropR ..).seq (saveL ..)
  exact ((dropR _ (bits x) (.inl b)).seq ((saveR _ _ sep).seq
    (t.seq ((dropL ..).seq ((saveL _ _ (.inl b)).seq
      ((saveL _ _ sep).seq (u.seq v))))))).weaken (by omega)

private theorem shuttle_run (keep : Bool) (a : Word) :
    Fast (shuttle keep) (bits a ++ sep::l,bits x)
      (bits (held keep x a) ++ sep::(bits x.reverse ++ l),[])
      (x.length*(4*(a.length+x.length)+11)+1) := by
  induction x generalizing a l with
  | nil =>
    rw [show held keep [] a = a by simp [held],List.length_nil,Nat.zero_mul]
    exact .stop rfl
  | cons b x ih =>
    let c := if keep then b::a else a
    have h : Fast (.branch one (insert keep true) (insert keep false))
        (bits a ++ sep::l,bits (b::x)) (bits c ++ sep::.inl b::l,bits x) (4*a.length+9+1) :=
      .branch (by cases b <;> exact insert_run ..)
    have ht := ih (.inl b::l) c
    rw [show held keep (b::x) a = held keep x c by cases keep <;> simp [held,c],
      List.reverse_cons,bit_append,List.append_assoc]
    apply (Fast.more (b := right) rfl h ht).weaken
    have bnd : c.length ≤ a.length+1 := by unfold c; split <;> simp
    rw [List.length_cons,Nat.succ_mul x.length]
    have := Nat.mul_le_mul_left x.length (show 4*(c.length+x.length)+11 ≤
      4*(a.length+(x.length+1))+11 by omega)
    omega

def copy := pushL sep ;; pushL sep ;; pushL sep ;; shuttle true ;; rewindR ;; popL
def exchange := shuttle false ;; rewindR ;; popL
def saved (x : Word) (l : Tape) := bits x.reverse ++ sep::l

theorem copy_run : Fast copy (l,bits x) (saved x (sep::l),bits x)
    (x.length*(4*x.length+11)+2*x.length+6) := by
  have h := shuttle_run (sep::sep::l) x true []
  simp only [held,if_true,List.append_nil,List.length_nil,Nat.zero_add] at h
  have g := sweepR (sep::saved x (sep::l)) [] x.reverse rfl
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  exact ((saveL _ _ sep).seq ((saveL _ _ sep).seq ((saveL _ _ sep).seq
    (h.seq (g.seq (dropL ..)))))).weaken (by omega)

theorem exchange_run :
    Fast exchange (saved x (sep::l),bits y) (saved y l,bits x)
      (y.length*(4*(x.length+y.length)+11)+2*x.length+3) := by
  have h := shuttle_run (sep::l) y false x.reverse
  rw [List.length_reverse] at h
  have g := sweepR (sep::saved y l) [] x.reverse rfl
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  exact (h.seq (g.seq (dropL ..))).weaken (by omega)

private def zipLoop := Code.loop left (toRight ;; pushR (.inl true))
def combine := pushR (.inl false) ;; zipLoop ;; popL
def append := rewindR ;; popL

private theorem zip_run :
    Fast zipLoop (bits x ++ sep::l,bits y) (sep::l,bits (escape x.reverse ++ y))
      (3*x.length+1) := by
  induction x generalizing y with
  | nil => exact .stop rfl
  | cons a x ih =>
    rw [List.reverse_cons,show escape (x.reverse ++ [a]) = escape x.reverse ++ [true,a] from
      List.flatMap_append,List.append_assoc]
    exact (Fast.more (b := left) rfl ((crossR _ _ (.inl a)).seq (saveR _ _ (.inl true)))
      (ih (true::a::y))).weaken (by simp only [List.length_cons]; omega)

theorem combine_run : Fast combine (saved x l,bits y) (l,bits (pack x y)) (3*x.length+3) := by
  have g := zip_run l x.reverse (false::y)
  rw [List.reverse_reverse,List.length_reverse] at g
  exact ((saveR (saved x l) (bits y) (.inl false)).seq (g.seq (dropL ..))).weaken (by omega)

theorem append_run : Fast append (saved x l,bits y) (l,bits (x++y)) (3*x.length+3) := by
  have g := sweepR (sep::l) (bits y) x.reverse rfl
  rw [List.reverse_reverse,List.length_reverse,← bit_append] at g
  exact (g.seq (dropL ..)).weaken (by omega)

theorem constant_run :
    ∃ p, ∀ (u : Tape) (z : Word), Fast p (u,bits z) (u,bits x) (2*z.length+1+x.length) := by
  induction x with
  | nil => exact ⟨clear,erase⟩
  | cons a x ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨p ;; pushR (.inl a),fun u z => ((h u z).seq (saveR ..)).weaken (by simp [Nat.add_assoc])⟩

#print axioms copy_run
#print axioms exchange_run
#print axioms combine_run
#print axioms first_run
end Exchange.FixedCeiling.BitMachine
