import BitTests

namespace Exchange.FixedCeiling.BitMachine

variable {I : Type} {e y : I → Word}

def Part (e y : I → Word) (ok : I → Prop) :=
  Time (fun i : {i // ok i} => e i.val) (fun i => y i.val)

theorem Part.cover {J : Type} {ok : I → Prop} (f : J → I)
    (covers : ∀ i, ok i → ∃ j, f j = i)
    (h : Time (fun j => e (f j)) (fun j => y (f j))) : Part e y ok := by
  let g (i : {i // ok i}) := Classical.choose (covers i.val i.property)
  have eq (i : {i // ok i}) : f (g i) = i.val := Classical.choose_spec (covers i.val i.property)
  simpa only [eq] using h.pull g

/-- Finite dispatch on a computed tag. Case decompositions in the
proof only reindex uniform programs on the *same* input word. -/
theorem Time.byTags {tag : I → Nat} (test : Time e (fun i => num (tag i))) (n : Nat)
    (range : ∀ i, tag i < n) (cases : ∀ k, k < n → Part e y (fun i => tag i = k)) :
    Time e y := by
  suffices ∀ m, m ≤ n → ∀ {J : Type} (f : J → I), (∀ j, tag (f j) < m) →
      Time (fun j => e (f j)) (fun j => y (f j)) from
    this n (Nat.le_refl _) (fun i => i) range
  intro m
  induction m with
  | zero =>
    intro _ J f h
    exact (Time.const _ []).eq (fun j => False.elim (Nat.not_lt_zero _ (h j)))
  | succ m ih =>
    intro le J f h
    apply ((test.pull f).num_eq (Time.const _ (num m))).split
    · exact Time.pull (cases m le)
        (fun j : {j // decide (tag (f j) = m) = true} => ⟨f j.val,of_decide_eq_true j.property⟩)
    · apply ih (by omega) (fun j : {j // decide (tag (f j) = m) = false} => f j.val)
      intro j
      have : tag (f j.val) ≠ m := of_decide_eq_false j.property
      have := h j.val
      omega

abbrev Job := Table.Job Label
abbrev Check := Table.Test Label
abbrev Op := Table.Op Label
abbrev VList := List Label

def testBits : Check → Word
  | .roots x r => pack (num 0) (pack (rows edge x) (rows vertex r))
  | .cycle x y => pack (num 1) (pack (rows edge x) (rows edge y))

def kind : Job → Nat
  | .search .. => 0
  | .mids .. => 1
  | .roots .. => 2
  | .cuts .. => 3
  | .edge .. => 4

def fields : Job → Word
  | .search i x y => pack (num i) (pack (rows edge x) (rows edge y))
  | .mids i x y z r => pack (num i) (pack (rows edge x)
      (pack (rows edge y) (pack (rows edge z) (rows edge r))))
  | .roots x z r => pack (rows edge x) (pack (rows vertex z) (rows vertex r))
  | .cuts t z r => pack (testBits t) (pack (rows vertex z) (rows vertex r))
  | .edge x y => pack (rows edge x) (rows edge y)

def job (j : Job) := pack (num (kind j)) (fields j)

inductive Task where
  | call (j : Job)
  | give (b : Bool)
  | mix (both : Bool)

def token : Task → Word
  | .call j => true::job j
  | .give b => false::false::truth b
  | .mix b => false::true::truth b

/-- Postfix continuations. `three` reduces the first two bits before
evaluating the third operand, just as `Op.eval` does. -/
def expand : Op → List Task
  | .ret b => [.give b]
  | .call j => [.call j]
  | .fork b j k => [.call j,.call k,.mix b]
  | .three j k l => [.call j,.call k,.mix true,.call l,.mix true]

namespace Time
variable {G : I → Graph} {r : I → VList} {t : I → Check}

private def tag : Check → Nat
  | .roots .. => 0
  | .cycle .. => 1

theorem check (h : Time e (fun i => table (G i))) (u : Time e (fun i => testBits (t i)))
    (s : Time e (fun i => rows vertex (r i))) :
    Time e (fun i => truth ((G i).test (t i) (r i))) := by
  let data : Check → Word := fun
    | .roots x a => pack (rows edge x) (rows vertex a)
    | .cycle x y => pack (rows edge x) (rows edge y)
  have f : Time e (fun i => pack (num (tag (t i))) (data (t i))) :=
    u.eq (fun i => by cases t i <;> rfl)
  apply f.fst.byTags 2 (fun i => by cases t i <;> simp [tag])
  intro j lt
  match j with
  | 0 =>
    let K := {i : I × Mask × VList // t i.1 = .roots i.2.1 i.2.2}
    let k (p : K) := p.val.1
    apply Part.cover k
    · intro i g
      cases w : t i with
      | roots x a => exact ⟨⟨(i,x,a),w⟩,rfl⟩
      | cycle => simp [w,tag] at g
    · have eq (p : K) : t (k p) = .roots p.val.2.1 p.val.2.2 := p.property
      have z : Time (fun p => e (k p)) (fun p =>
          pack (rows edge p.val.2.1) (rows vertex p.val.2.2)) :=
        (f.snd.pull k).eq (fun p => by rw [eq])
      exact ((h.pull k).wall z.fst z.snd (s.pull k)).eq (fun p => by rw [eq]; rfl)
  | 1 =>
    let K := {i : I × Mask × Mask // t i.1 = .cycle i.2.1 i.2.2}
    let k (p : K) := p.val.1
    apply Part.cover k
    · intro i g
      cases w : t i with
      | roots => simp [w,tag] at g
      | cycle x y => exact ⟨⟨(i,x,y),w⟩,rfl⟩
    · have eq (p : K) : t (k p) = .cycle p.val.2.1 p.val.2.2 := p.property
      have z : Time (fun p => e (k p)) (fun p =>
          pack (rows edge p.val.2.1) (rows edge p.val.2.2)) :=
        (f.snd.pull k).eq (fun p => by rw [eq])
      exact ((h.pull k).uncut z.fst z.snd (s.pull k)).eq (fun p => by rw [eq]; rfl)
  | _+2 => omega

private theorem jobOf (j : I → Job) (n : Nat) (shape : ∀ i, kind (j i) = n)
    (p : Time e (fun i => fields (j i))) : Time e (fun i => job (j i)) :=
  ((Time.const _ (num n)).pair p).eq (fun i => by rw [job,shape])

private theorem give {b : I → Bool} (t : Time e (fun i => truth (b i))) :
    Time e (fun i => rows token (expand (.ret (b i)))) :=
  ((t.cons false).cons false).pair (.const _ [])

private theorem call {j : I → Job} (t : Time e (fun i => job (j i))) :
    Time e (fun i => rows token (expand (.call (j i)))) :=
  (t.cons true).pair (.const _ [])

private theorem fork (both : Bool) {j k : I → Job} (p : Time e (fun i => job (j i)))
    (q : Time e (fun i => job (k i))) :
    Time e (fun i => rows token (expand (.fork both (j i) (k i)))) :=
  (p.cons true).pair ((q.cons true).pair (.const _ (rows token [.mix both])))

private theorem three {j k l : I → Job} (p : Time e (fun i => job (j i)))
    (q : Time e (fun i => job (k i))) (r : Time e (fun i => job (l i))) :
    Time e (fun i => rows token (expand (.three (j i) (k i) (l i)))) :=
  (p.cons true).pair ((q.cons true).pair ((Time.const _ (token (.mix true))).pair
    ((r.cons true).pair (.const _ (rows token [.mix true])))))

private theorem start (k : Nat) (h : Time e (fun i => table (G i))) {n : I → Nat} {x y : I → Mask}
    (a : Time e (fun i => num (n i))) (l : Time e (fun i => rows edge (x i)))
    (r : Time e (fun i => rows edge (y i))) :
    Time e (fun i => rows token (expand ((G i).next k (.search (n i) (x i) (y i))))) := by
  have roots {z : I → Mask} (m : Time e (fun i => rows edge (z i))) :=
    jobOf (fun i => .roots (z i) [] (G i).vs) 2 (fun _ => rfl)
      (m.pair ((Time.const _ []).pair h.nodes))
  have endJob := jobOf (fun i => .edge (x i) (y i)) 4 (fun _ => rfl) (l.pair r)
  have init := ((h.degree l).and (h.degree r)).select (three (roots l) (roots r) endJob)
    (Time.const _ (rows token (expand (.ret false))))
  have recJob := call (jobOf (fun i => .mids (n i-1) (x i) (y i) [] (G i).es) 1
    (fun _ => rfl) (a.pred.pair (l.pair (r.pair ((Time.const _ []).pair h.edges)))))
  apply ((a.num_eq (Time.const _ (num 0))).select init recJob).eq
  intro i
  cases n i with
  | zero => simp only [Table.next,Table.dispatch,decide_true,if_true]; split <;> rfl
  | succ => rfl

private theorem mids (k : Nat) (G : I → Graph) {n : I → Nat}
    {x y z rest : I → Mask} (a : Time e (fun i => num (n i)))
    (l : Time e (fun i => rows edge (x i))) (r : Time e (fun i => rows edge (y i)))
    (b : Time e (fun i => rows edge (z i))) (u : Time e (fun i => rows edge (rest i))) :
    Time e (fun i => rows token (expand ((G i).next k (.mids (n i) (x i) (y i) (z i) (rest i))))) := by
  refine list (fun _ => edge) rest u ?_ ?_
  · intro J g eq
    have left := jobOf (fun i => .search (n i) (x i) (z i)) 0 (fun _ => rfl) (a.pair (l.pair b))
    have right := jobOf (fun i => .search (n i) (z i) (y i)) 0 (fun _ => rfl) (a.pair (b.pair r))
    exact ((fork true left right).pull g).eq (fun i => by rw [eq]; rfl)
  · intro J g w t eq p q
    have base := jobOf (fun i => .mids (n (g i)) (x (g i)) (y (g i)) (z (g i)) (t i)) 1
      (fun _ => rfl) ((a.pull g).pair ((l.pull g).pair ((r.pull g).pair ((b.pull g).pair q))))
    have more := jobOf (fun i => .mids (n (g i)) (x (g i)) (y (g i)) (z (g i) ++ [w i]) (t i)) 1
      (fun _ => rfl) ((a.pull g).pair ((l.pull g).pair ((r.pull g).pair
        ((((b.pull g).cat (p.pair (.const _ []))).eq
          (fun i => (rows.append edge (z (g i)) [w i]).symm)).pair q))))
    exact (fork false base more).eq (fun i => by rw [eq]; rfl)

private theorem vertices (k : Nat) (G : I → Graph) {v : I → VList}
    (chosen : Time e (fun i => rows vertex (r i))) (rest : Time e (fun i => rows vertex (v i)))
    (next : I → VList → VList → Job) (both : Bool)
    (split : ∀ i a t, (G i).next k (next i (r i) (a::t)) =
      .fork both (next i (r i) t) (next i (r i++[a]) t))
    (form : ∀ {J : Type} (g : J → I) (u w : J → VList), Time (fun j => e (g j)) (fun j => rows vertex (u j)) →
      Time (fun j => e (g j)) (fun j => rows vertex (w j)) →
      Time (fun j => e (g j)) (fun j => job (next (g j) (u j) (w j))))
    (base : Time e (fun i => rows token (expand ((G i).next k (next i (r i) []))))) :
    Time e (fun i => rows token (expand ((G i).next k (next i (r i) (v i))))) := by
  refine list (fun _ => vertex) v rest ?_ ?_
  · intro J g eq
    exact (base.pull g).eq (fun _ => by rw [eq])
  · intro J g a t eq p q
    have x := form g (fun j => r (g j)) t (chosen.pull g) q
    have y := form g (fun j => r (g j)++[a j]) t
      (((chosen.pull g).cat (p.pair (.const _ []))).eq
        (fun j => (rows.append vertex (r (g j)) [a j]).symm)) q
    exact (fork both x y).eq (fun _ => by rw [eq,split])

private theorem roots (k : Nat) (h : Time e (fun i => table (G i))) {x : I → Mask} {v : I → VList}
    (l : Time e (fun i => rows edge (x i)))
    (z : Time e (fun i => rows vertex (r i))) (u : Time e (fun i => rows vertex (v i))) :
    Time e (fun i => rows token (expand ((G i).next k (.roots (x i) (r i) (v i))))) := by
  refine vertices k G z u (fun i => .roots (x i)) false (fun _ _ _ => rfl) ?_ ?_
  · intro J g s t a b
    exact jobOf (fun j => .roots (x (g j)) (s j) (t j)) 2 (fun _ => rfl)
      ((l.pull g).pair (a.pair b))
  · have test := (Time.const e (num 0)).pair (l.pair z)
    have c := call (jobOf (fun i => .cuts (.roots (x i) (r i)) [] (G i).vs) 3 (fun _ => rfl)
      (test.pair ((Time.const _ []).pair h.nodes)))
    apply ((z.length.le (Time.const _ (num k))).select c
      (.const _ (rows token (expand (.ret false))))).eq
    intro i
    simp only [Table.next,Table.dispatch,decide_eq_true_eq]
    split <;> rfl

private theorem cuts (k : Nat) (h : Time e (fun i => table (G i))) {v : I → VList}
    (l : Time e (fun i => testBits (t i)))
    (z : Time e (fun i => rows vertex (r i))) (u : Time e (fun i => rows vertex (v i))) :
    Time e (fun i => rows token (expand ((G i).next k (.cuts (t i) (r i) (v i))))) := by
  refine vertices k G z u (fun i => .cuts (t i)) true (fun _ _ _ => rfl) ?_ (give (h.check l z))
  intro J g s w a b
  exact jobOf (fun j => .cuts (t (g j)) (s j) (w j)) 3 (fun _ => rfl) ((l.pull g).pair (a.pair b))

private theorem edgeStep (k : Nat) (h : Time e (fun i => table (G i))) {x y : I → Mask}
    (l : Time e (fun i => rows edge (x i))) (r : Time e (fun i => rows edge (y i))) :
    Time e (fun i => rows token (expand ((G i).next k (.edge (x i) (y i))))) := by
  have eq := (l.subE r).and (r.subE l)
  have test := (Time.const e (num 1)).pair (l.pair r)
  have c := call (jobOf (fun i => .cuts (.cycle (x i) (y i)) [] (G i).vs) 3 (fun _ => rfl)
    (test.pair ((Time.const _ []).pair h.nodes)))
  apply (eq.select (.const _ (rows token (expand (.ret true))))
    ((h.move l r).select c (.const _ (rows token (expand (.ret false)))))).eq
  intro i
  simp only [Table.next,Table.dispatch,Table.same]
  split <;> try split
  all_goals rfl

theorem dispatch (k : Nat) : Time (fun z : Graph × Job => pack (table z.1) (job z.2))
    (fun z => rows token (expand (z.1.next k z.2))) := by
  have h := Time.id (fun z : Graph × Job => pack (table z.1) (pack (num (kind z.2)) (fields z.2)))
  apply h.snd.fst.byTags 5 (fun z => by cases z.2 <;> simp [kind])
  intro t lt
  match t with
  | 0 =>
    let g := fun z : Graph × Nat × Mask × Mask => (z.1,Table.Job.search (V := Label) z.2.1 z.2.2.1 z.2.2.2)
    apply Part.cover g
    · rintro ⟨G,j⟩ m; cases j <;> simp [kind,g] at m ⊢
    · have a := (h.pull g).snd.snd
      exact start k (h.pull g).fst a.fst a.snd.fst a.snd.snd
  | 1 =>
    let g := fun z : Graph × Nat × Mask × Mask × Mask × Mask =>
      (z.1,Table.Job.mids (V := Label) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    apply Part.cover g
    · rintro ⟨G,j⟩ m; cases j <;> simp [kind,g] at m ⊢
    · have a := (h.pull g).snd.snd
      exact mids k (fun z => (g z).1) a.fst a.snd.fst a.snd.snd.fst a.snd.snd.snd.fst a.snd.snd.snd.snd
  | 2 =>
    let g := fun z : Graph × Mask × VList × VList => (z.1,Table.Job.roots z.2.1 z.2.2.1 z.2.2.2)
    apply Part.cover g
    · rintro ⟨G,j⟩ m; cases j <;> simp [kind,g] at m ⊢
    · have a := (h.pull g).snd.snd
      exact roots k (h.pull g).fst a.fst a.snd.fst a.snd.snd
  | 3 =>
    let g := fun z : Graph × Check × VList × VList => (z.1,Table.Job.cuts z.2.1 z.2.2.1 z.2.2.2)
    apply Part.cover g
    · rintro ⟨G,j⟩ m; cases j <;> simp [kind,g] at m ⊢
    · have a := (h.pull g).snd.snd
      exact cuts k (h.pull g).fst a.fst a.snd.fst a.snd.snd
  | 4 =>
    let g := fun z : Graph × Mask × Mask => (z.1,Table.Job.edge (V := Label) z.2.1 z.2.2)
    apply Part.cover g
    · rintro ⟨G,j⟩ m; cases j <;> simp [kind,g] at m ⊢
    · have a := (h.pull g).snd.snd
      exact edgeStep k (h.pull g).fst a.fst a.snd
  | _+5 => omega

#print axioms byTags
#print axioms check
#print axioms dispatch
end Time
end Exchange.FixedCeiling.BitMachine
