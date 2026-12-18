import BitIndex

namespace Exchange.FixedCeiling.BitMachine
open WordCNF Options
variable {q m : Nat} {I : Type} {n : I → Nat} {e : I → BitMachine.Word}
  {G : ∀ i, Network (Var (n i) q)}

def addr (F : Network (Var m q)) (u : F.Socket) := ident u.1 ++ Codec.pin.bits (pin u.2)
def matched (F : Network (Var m q)) (u : F.Socket) (c : Bool) : F.Socket :=
  ⟨u.1,mate (F.sign u.1) c u.2⟩

structure Live (e : I → BitMachine.Word) (G : ∀ i, Network (Var (n i) q))
    (u : ∀ i, (G i).Socket) : Prop where
  name : Time e (fun i => ident (u i).1)
  src : Time e (fun i => addr (G i) (u i))
  dst : Time e (fun i => addr (G i) ((G i).wire (u i)))
  option : ∀ c, Time e (fun i => addr (G i) (matched (G i) (u i) c))

private theorem forward {j : ∀ i, Fin (n i+1)} (h : Time e (fun i => num (n i+1)))
    (a : Time e (fun i => num (j i).val)) :
    Time e (fun i => num (Network.forward (j i)).val) := by
  apply ((a.lt h.pred).select a.succ (.const _ (num 0))).eq
  intro i
  simp only [Network.forward,decide_eq_true_eq,Nat.succ_sub_one]
  split <;> rfl

private theorem backward {j : ∀ i, Fin (n i+1)} (h : Time e (fun i => num (n i+1)))
    (a : Time e (fun i => num (j i).val)) :
    Time e (fun i => num (Network.backward (j i)).val) := by
  apply ((a.num_eq (.const _ (num 0))).select h.pred a.pred).eq
  intro i
  simp only [Network.backward,decide_eq_true_eq,Nat.succ_sub_one]
  split <;> rfl

private def boxBits (x : BitMachine.Word) (j : Nat) (b : Bool) :=
  x ++ false::(Codec.unary.bits j ++ [b])
private def jointBits (x : BitMachine.Word) (j : Nat) := x ++ true::Codec.unary.bits j

private theorem boxTime {x : I → BitMachine.Word} {d : I → Nat} {b : I → Bool}
    (a : Time e x) (j : Time e (fun i => num (d i))) (t : Time e (fun i => truth (b i))) :
    Time e (fun i => boxBits (x i) (d i) (b i)) := a.cat ((j.unary.cat t.bit).cons false)

private theorem jointTime {x : I → BitMachine.Word} {d : I → Nat}
    (a : Time e x) (j : Time e (fun i => num (d i))) :
    Time e (fun i => jointBits (x i) (d i)) := a.cat (j.unary.cons true)

namespace Ready
variable (h : Ready e G) {o : ∀ i, (G i).Pos} {p : ∀ i, (G i).Pos × Bool}
  {x : ∀ i, Var (n i) q} {b : ∀ i, Box (G i).size}
include h

private theorem roll (a : Time e (fun i => position (o i))) :
    Time e (fun i => position ((G i).roll (o i))) :=
  a.fst.pair (forward (j := fun i => (o i).2) (h.width (j := fun i => (o i).1) a.fst) a.snd)

private theorem undo (a : Time e (fun i => position (o i))) :
    Time e (fun i => position ((G i).undo (o i))) :=
  a.fst.pair (backward (j := fun i => (o i).2) (h.width (j := fun i => (o i).1) a.fst) a.snd)

private theorem splice (a : Time e (fun i => position (o i))) :
    Time e (fun i => position ((G i).splice Network.forward (o i))) := by
  have advance := forward (j := fun i => (o i).1) h.height a.fst
  apply ((a.snd.num_eq (.const _ (num 0))).select (advance.pair (.const _ (num 0))) a).eq
  intro i
  simp only [Network.splice,decide_eq_true_eq]
  split <;> rfl

private theorem send (side : Bool) (a : Time e (fun i => visit (p i))) :
    Time e (fun i => visit ((G i).send (p i,side)).1) := by
  have r := h.roll (o := fun i => (p i).1) a.fst
  cases side with
  | false =>
    have s := h.splice r
    have t := h.undo (o := fun i => (p i).1) a.fst
    apply (a.snd.select (t.pair (.const _ (truth true))) (s.pair (.const _ (truth false)))).eq
    intro i
    dsimp only
    rcases p i with ⟨z,(_|_)⟩ <;> rfl
  | true =>
    apply (a.snd.select (r.pair (.const _ (truth false))) (a.fst.pair (.const _ (truth true)))).eq
    intro i
    dsimp only
    rcases p i with ⟨z,(_|_)⟩ <;> rfl

private theorem point (side : Bool) (a : Time e (fun i => visit (p i))) :
    Time e (fun i => addr (G i) ((G i).point (p i).1 (p i).2 side)) :=
  boxTime (h.name a) (h.rank a) (.const _ (truth side))

private theorem routed (side : Bool) (a : Time e (fun i => visit (p i))) :
    Time e (fun i => addr (G i) ((G i).wire ((G i).point (p i).1 (p i).2 side))) := by
  apply (h.point side (h.send side a)).eq
  intro i
  rw [Network.wire,Network.at_point]
  rcases p i with ⟨z,(_|_)⟩ <;> cases side <;> rfl

private theorem permutation (side c : Bool) (a : Time e (fun i => ident (b i).1))
    (d : Time e (fun i => num (b i).2.val)) :
    Time e (fun i => boxBits (ident (b i).1) (b i).2.val
      (side ^^ ((G i).sign (b i).1 (b i).2 == c))) :=
  boxTime a d (Time.gate (fun s t => s ^^ (t == c)) (.const _ (truth side)) (h.sign (b := b) a d))

private theorem boxMate (side c : Bool) (a : Time e (fun i => ident (b i).1))
    (d : Time e (fun i => num (b i).2.val)) :
    Time e (fun i => addr (G i) (matched (G i) ⟨(b i).1,.box (b i).2 side⟩ c)) := by
  have keep := h.permutation (b := b) side c a d
  cases side with
  | false => exact keep
  | true =>
    cases c with
    | false =>
      apply ((d.lt (h.size a)).select (jointTime a d) keep).eq
      intro i
      simp only [matched,mate,swap,Options.link,Bool.false_eq_true,if_false,decide_eq_true_eq]
      split <;> rfl
    | true =>
      apply (((Time.const _ (num 0)).lt d).select (jointTime a d.pred) keep).eq
      intro i
      simp only [matched,mate,swap,Options.link,if_true,decide_eq_true_eq]
      split <;> rfl

theorem boxPin (side : Bool) (a : Time e (fun i => visit (p i))) :
    Live e G (fun i => (G i).point (p i).1 (p i).2 side) :=
  ⟨h.name a,h.point side a,h.routed side a,fun c =>
    h.boxMate (b := fun i => (G i).box (p i)) side c (h.name a) (h.rank a)⟩

theorem jointPin {j : ∀ i, Fin ((G i).size (x i))}
    (a : Time e (fun i => ident (x i))) (d : Time e (fun i => num (j i).val)) :
    Live e G (fun i => ⟨x i,.joint (j i)⟩) := by
  refine ⟨a,jointTime a d,jointTime a d,?_⟩
  intro c
  have t : Time e (fun i => num (cut c (j i)).val) := by
    cases c
    · exact d
    · exact d.succ
  exact h.permutation (b := fun i => ⟨x i,cut c (j i)⟩) true c a t

#print axioms boxPin
#print axioms jointPin
end Ready
end Exchange.FixedCeiling.BitMachine
