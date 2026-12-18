import BitRead
import Binary

namespace Exchange.FixedCeiling.BitMachine

def vertex := Codec.vertex.bits
def edge (p : Label × Label) := pack (vertex p.1) (vertex p.2)
def table (G : Table Label) := pack (rows vertex G.vs) (rows edge G.es)
def instanceBits (I : Instance Label) :=
  pack (rows vertex I.graph.vs) (pack (rows edge I.graph.es)
    (pack (rows edge I.start) (pack (rows edge I.goal) (rows edge I.tour))))

namespace Reader
variable {α : Type} {a : Codec α} {f : α → Word}

private def pending (p : Word × Word) := true::pack p.1 p.2

private def readOne (a : Codec α) (f : α → Word) (p : Word × Word) : Word :=
  match p.1 with
  | [] => [false]
  | false::t => false::true::pack p.2 t
  | true::t =>
    match a.read t with
    | none => [false]
    | some (x,s) => pending (s,p.2 ++ pack (f x) [])

private theorem step (h : Reader a f) : Time pending (readOne a f) := by
  have pair : Time pending (fun p => pack p.1 p.2) := (Time.id _).tail
  refine pair.fst.word ?_ ?_
  · intro J g eq
    exact (Time.const _ [false]).eq (fun j => by simp [readOne,eq])
  · intro b J g t eq ct
    have acc := pair.snd.pull g
    cases b
    · exact (((acc.pair ct).cons true).cons false).eq (fun j => by simp [readOne,eq])
    · refine h.inspect ct [false] (fun j e => by simp [readOne,eq,e]) ?_
      intro K k x s m cx cs
      have out := cs.pair ((acc.pull k).cat (cx.pair (.const _ [])))
      exact (out.cons true).eq (fun j => by simp [readOne,eq,m,pending])

private theorem consumed (h : Reader a f) (t : Nat) (w : Word) (xs : List α) (u : Word)
    (r : a.readRows t w = some (xs,u)) : w = a.many.bits xs ++ u := by
  induction t generalizing w xs with
  | zero => simp [Codec.readRows] at r
  | succ t ih =>
    rcases w with _|⟨(_|_),w⟩
    · contradiction
    · simp [Codec.readRows] at r; obtain ⟨rfl,rfl⟩ := r; rfl
    · cases e : a.read w with
      | none => simp [Codec.readRows,e] at r
      | some p =>
        obtain ⟨x,s⟩ := p
        cases d : a.readRows t s with
        | none => simp [Codec.readRows,e,d] at r
        | some p =>
          obtain ⟨ys,v⟩ := p
          simp [Codec.readRows,e,d] at r
          obtain ⟨rfl,rfl⟩ := r
          change true::w = (true::(a.bits x ++ a.many.bits ys)) ++ v
          rw [h.exactRead _ _ _ e,ih s ys d,List.cons_append,List.append_assoc]

private theorem scan (h : Reader a f) (n k : Nat)
    (item : ∀ t x s, List.length t ≤ n → a.read t = some (x,s) → (f x).length ≤ k)
    (fuel : Nat) (w acc : Word) (size : w.length ≤ n) (enough : w.length ≤ fuel)
    (inv : acc.length + w.length*(2*k+1) ≤ n*(2*k+1)) :
    ∃ t, t ≤ w.length+1 ∧ Passes pending (readOne a f) (2*n+2+n*(2*k+1))
      (pending (w,acc)) (false::answer (fun xs => acc ++ rows f xs) (a.readRows fuel w)) t := by
  have bound : (pending (w,acc)).length ≤ 2*n+2+n*(2*k+1) := by simp [pending]; omega
  induction fuel generalizing w acc with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact ⟨1,by decide,.cons ([],acc) rfl bound .nil⟩
  | succ t ih =>
    rcases w with _|⟨(_|_),w⟩
    · exact ⟨1,by decide,.cons ([],acc) rfl bound .nil⟩
    · refine ⟨1,by omega,.cons (false::w,acc) rfl bound ?_⟩
      simp only [Codec.readRows,answer,tag,rows,List.append_nil,readOne]
      exact .nil
    · rw [List.length_cons] at size inv enough ⊢
      cases e : a.read w with
      | none =>
        refine ⟨1,by omega,.cons (true::w,acc) rfl bound ?_⟩
        simp [Codec.readRows,readOne,e,answer,tag]
        exact .nil
      | some p =>
        obtain ⟨x,s⟩ := p
        have u := h.exactRead _ _ _ e
        have le : s.length ≤ w.length := by rw [u,List.length_append]; omega
        have b := item w x s (by omega) e
        have a' : (acc ++ pack (f x) []).length + s.length*(2*k+1) ≤ n*(2*k+1) := by
          have := Nat.mul_le_mul_right (2*k+1) le
          rw [Nat.succ_mul w.length] at inv
          rw [List.length_append,pack_size,List.length_nil]; omega
        obtain ⟨j,q,z⟩ := ih s (acc ++ pack (f x) []) (by omega) (by omega) a'
          (by simp only [pending,List.length_cons,pack_size]; omega)
        refine ⟨j+1,by omega,.cons (true::w,acc) rfl bound ?_⟩
        cases d : a.readRows t s with
        | none =>
          simp [readOne,e,Codec.readRows,d,answer,tag] at z ⊢
          exact z
        | some p =>
          obtain ⟨ys,v⟩ := p
          simp [readOne,e,Codec.readRows,d,answer,tag,rows,pack,List.append_assoc] at z ⊢
          exact z

theorem many (h : Reader a f) : Reader a.many (rows f) := by
  refine ⟨fun w => h.consumed w.length w,?_⟩
  obtain ⟨p,b⟩ := h.time.size
  have sz := Small.input (fun w => w)
  have cap := (((Small.const _ 2).mul sz).add (.const _ 2)).add
    (sz.mul (((Small.const _ 2).mul (sz.bind p)).add (.const _ 1)))
  have start : Time (fun w => w) (fun w => pending (w,[])) :=
    ((Time.id _).pair (.const _ [])).cons true
  have done : Time (fun w => w) (fun w => false::answer (rows f) (a.many.read w)) := by
    refine start.iterate h.step cap (sz.add (.const _ 1)) ?_ (fun _ => rfl)
    intro w
    apply h.scan w.length (p.eval w.length) _ w.length w [] (Nat.le_refl _) (Nat.le_refl _)
      (by simp)
    intro t x s le e
    have r := Nat.le_trans (b t) (p.mono le)
    simp [answer,e,tag] at r
    omega
  exact done.tail

theorem label : Reader Codec.vertex vertex := by
  have k : Reader Codec.key Codec.key.bits := by
    apply ((unary.cat unary).alt (unary.alt bit)).via
    rintro (⟨_,_⟩|(_|_)) <;> rfl
  have u : Reader Codec.pin Codec.pin.bits := by
    apply ((unary.cat bit).alt unary).via
    rintro (⟨_,_⟩|_) <;> rfl
  have z := k.cat u
  have p := unary.cat unary
  unfold vertex Codec.vertex
  dsimp only
  apply ((z.cat bit).alt ((z.cat p).alt p)).via
  rintro (⟨_,_⟩|(⟨_,_⟩|⟨_,_⟩)) <;> rfl

theorem packet : Reader Codec.packet instanceBits := by
  have e := (label.pair label).many
  unfold Codec.packet instanceBits edge
  dsimp only
  apply (label.many.pair (e.pair (e.pair (e.pair e)))).via
  rintro ⟨_,_,_,_,_⟩; rfl

theorem unpack : Time (fun w => w) (fun w => tag instanceBits (Codec.unpack w)) := by
  refine packet.inspect (.id _) [] (fun w h => by simp [Codec.unpack,h,tag]) ?_
  intro J k x t eq cx ct
  apply (ct.nonempty.select (.const _ []) (cx.cons true)).eq
  intro j
  simp only [Codec.unpack,eq]
  cases t j <;> rfl

theorem canonical {w I} : Codec.unpack w = some I ↔ w = Codec.packet.bits I := by
  constructor
  · intro h
    cases e : Codec.packet.read w with
    | none => simp [Codec.unpack,e] at h
    | some p =>
      obtain ⟨z,t⟩ := p
      cases t with
      | nil =>
        simp [Codec.unpack,e] at h
        subst z
        simpa using packet.exactRead _ _ _ e
      | cons => simp [Codec.unpack,e] at h
  · rintro rfl; exact Codec.roundtrip _

theorem unpackMachine : ∃ p : Code, ∃ c d, ∀ w : Word, ∃ t,
    t+1 ≤ clock c d w.length ∧
    p.machine.Trace (clock c d w.length) (p.machine.start w)
      (p.output (tag instanceBits (Codec.unpack w))) t ∧
    p.machine.step (p.output (tag instanceBits (Codec.unpack w))) =
      .inl (Codec.unpack w).isSome := by
  obtain ⟨p,c,d,h⟩ := unpack.machine
  refine ⟨p,c,d,fun w => ?_⟩
  obtain ⟨t,b,r,e⟩ := h w
  exact ⟨t,b,r,e.trans (by cases Codec.unpack w <;> rfl)⟩

#print axioms many
#print axioms label
#print axioms packet
#print axioms unpack
#print axioms canonical
#print axioms unpackMachine
end Reader
end Exchange.FixedCeiling.BitMachine
