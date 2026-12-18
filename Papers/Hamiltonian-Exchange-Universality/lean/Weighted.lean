import Peak
import Selector

namespace Exchange.Weighted
open Selector CNF

variable {ι : Type}
abbrev State (ι : Type) := Bits ι × Switch

def sel (s : Switch) (b : Bool) := if b then s.2 else s.1
def encode (z : State ι) : Bits (ι ⊕ Bool) := Sum.elim z.1 (sel z.2)
def decode (z : Bits (ι ⊕ Bool)) : State ι :=
  (fun i => z (.inl i),z (.inr false),z (.inr true))

theorem inverse (z : Bits (ι ⊕ Bool)) : encode (decode z) = z := by
  funext i
  rcases i with i|(_|_) <;> rfl

private theorem sel_same (s t : Switch) : sel s = sel t ↔ s = t :=
  ⟨fun h => Prod.ext (congrFun h false) (congrFun h true),congrArg sel⟩

private theorem sel_step (s t : Switch) : One (sel s) (sel t) ↔ Flip s t := by
  unfold One Flip Cart
  rcases s with ⟨u,v⟩
  rcases t with ⟨a,b⟩
  decide +revert

theorem moves (x y : State ι) : One (encode x) (encode y) ↔ Cart One Flip x y := by
  have same (i : ι ⊕ Bool) :
      pack (x.1,sel x.2) i = pack (y.1,sel y.2) i ↔ encode x i = encode y i := by
    cases i <;> simp [pack,encode]
  have e : One (pack (x.1,sel x.2)) (pack (y.1,sel y.2)) ↔
      One (encode x) (encode y) := by simp only [One,Ne,same]
  rw [← e,coordinates]
  simp only [Cart,sel_step,sel_same]

def original (c : Clause ι) : Clause (ι ⊕ Bool) :=
  c.map fun (i,b) => (.inl i,b)

def block10 (ι : Type) : Clause (ι ⊕ Bool) := [(.inr false,false),(.inr true,true)]

def require (y : Bits ι) (i : ι) : Clause (ι ⊕ Bool) :=
  [(.inr false,true),(.inr true,false),(.inl i,y i)]

/-- The last list adds one clause per occurrence, not per variable. -/
def theta (φ : CNF ι) (y : Bits ι) : CNF (ι ⊕ Bool) :=
  φ.map original ++ List.replicate φ.length (block10 ι) ++ (vars φ).map (require y)

def score (φ : CNF ι) (y : Bits ι) (z : State ι) :=
  bad φ z.1 + if z.2 = forbidden then φ.length else
    if z.2 = gate then (vars φ).countP (fun i => z.1 i != y i) else 0

theorem evaluate (φ : CNF ι) (y : Bits ι) (z : State ι) :
    bad (theta φ y) (encode z) = score φ y z := by
  have old : fails (encode z) ∘ original = fails z.1 := by
    funext c
    simp only [Function.comp_apply,fails,original,List.all_map]
    rfl
  unfold bad theta score
  rw [List.countP_append,List.countP_append,List.countP_map,old,
    List.countP_replicate,List.countP_map]
  rcases z with ⟨x,u,v⟩
  cases u <;> cases v <;>
    simp [bad,forbidden,gate,block10,require,Function.comp_def,fails,encode,sel]

private theorem occurrences_append (φ ψ : CNF ι) :
    (vars (φ ++ ψ)).length = (vars φ).length + (vars ψ).length := by
  simp [vars]

theorem size (φ : CNF ι) (y : Bits ι) :
    (vars (theta φ y)).length = 4*(vars φ).length + 2*φ.length := by
  have first : (vars (φ.map original)).length = (vars φ).length := by
    induction φ <;> simp_all [vars,original]
  have second (n : Nat) : (vars (List.replicate n (block10 ι))).length = 2*n := by
    induction n <;> simp_all [vars,block10,List.replicate_succ] <;> omega
  have third (vs : List ι) : (vars (vs.map (require y))).length = 3*vs.length := by
    induction vs <;> simp_all [vars,require] <;> omega
  rw [theta,occurrences_append,occurrences_append,first,second,third]; omega

variable {φ : CNF ι} {x y : Bits ι} {k : Nat}

theorem decode_walk :
    Feasible (bad (theta φ y)) One (encode (x,off)) (encode (x,on)) k ↔
    Feasible (score φ y) (Cart One Flip) (x,off) (x,on) k := by
  constructor
  · rintro ⟨n,w⟩
    refine ⟨n,w.lift decode ?_ ?_⟩
    · intro a h; simpa only [← evaluate,inverse] using h
    · intro a b r; apply (moves _ _).mp; simpa only [inverse]
  · rintro ⟨n,w⟩
    exact ⟨n,w.lift encode (fun a h => by simpa only [evaluate] using h)
      (fun r => (moves _ _).mpr r)⟩

private theorem through_target (w : Feasible (bad φ) One x y k) :
    Feasible (score φ y) (Cart One Flip) (x,off) (x,on) k := by
  obtain ⟨n,p⟩ := w
  let Q (z : State ι) := score φ y z ≤ k
  have left : Walk Q (Cart One Flip) (x,off) (y,off) n :=
    p.fix off (by intro a h; simpa [Q,score,off,gate,forbidden] using h)
  have right : Walk Q (Cart One Flip) (y,on) (x,on) n :=
    (p.reverse One.symm).fix on (by intro a h; simpa [Q,score,on,gate,forbidden] using h)
  have mid : Q (y,gate) := by simpa [Q,score,gate,forbidden] using p.finish
  have cross : Walk Q (Cart One Flip) (y,off) (y,on) 2 :=
    .cons (y := (y,gate)) left.finish (.inr ⟨rfl,by simp [Flip,Cart,off,gate]⟩)
      (.single mid (.inr ⟨rfl,by simp [Flip,Cart,gate,on]⟩) right.start)
  exact ⟨_,(left.append cross).append right⟩

/-- Equality of every violation sublevel reachability query, hence of
the optima. No bounded-occurrence or satisfiability input is needed. -/
theorem all_budgets (fin : FiniteSites ι) :
    Feasible (bad (theta φ y)) One (encode (x,off)) (encode (x,on)) k ↔
    Feasible (bad φ) One x y k := by
  rw [decode_walk]
  refine ⟨?_,through_target⟩
  rintro ⟨n,w⟩
  obtain ⟨z,s,i,j,e,p,q,_⟩ := leave w (by simp [off,on])
  have at_exit : score φ y (z,s) ≤ k := q.start
  rcases e with rfl|rfl
  · have pay : bad φ z + (vars φ).countP (fun i => z i != y i) ≤ k := by
      simpa [score,gate,forbidden] using at_exit
    obtain ⟨a,u,_⟩ := p.fst (P := fun x => bad φ x ≤ k) (by
      intro b h
      exact Nat.le_trans (Nat.le_add_right _ _) h)
    exact Reach.trans ⟨a,u⟩ (cube fin (fun _ h => Nat.le_trans (correction φ h) pay))
  · have pay : φ.length ≤ k := by
      simp [score] at at_exit
      omega
    exact cube fin (fun _ _ => Nat.le_trans List.countP_le_length pay)

theorem exact_peak (fin : FiniteSites ι) :
    Minimum (Feasible (bad (theta φ y)) One (encode (x,off)) (encode (x,on))) k ↔
    Minimum (Feasible (bad φ) One x y) k := by
  simp only [Minimum,all_budgets fin]

#print axioms moves
#print axioms evaluate
#print axioms size
#print axioms all_budgets
#print axioms exact_peak

end Exchange.Weighted
