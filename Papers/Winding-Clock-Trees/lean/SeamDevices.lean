import SeamCheck

namespace Exchange.Seam

def pin {E : Type} (a b c : E) (i : Label) := if i = 0 then a else if i = 1 then b else c
def signal (i : Label) : Mask Label := fun j => j != i

theorem signal_eq (i j : Label) : signal i = signal j ↔ i = j := by
  constructor
  · intro h
    simpa [signal] using (congrFun h i).symm
  · exact congrArg signal

theorem pin_list {E : Type} (i j k : E) : List.ofFn (pin i j k) = [i,j,k] := rfl

def sweep {n} (G : Graph (Fin n)) := (G.white.zip G.black).flatMap fun (x,y) => [x,y]

def pairs (m n : Nat) :=
  (List.ofFn (fun i : Fin m => i)).flatMap fun i => List.ofFn fun j : Fin n => (i,j)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Driver

def g : Graph (Fin 30) where
  white := [[1,4,7],[0,2,25],[3,5,27],[6,8,28],[9,11,23],
    [13,14,29],[10,12,22],[15,17,26],[19,20,21],[16,18,24]]
  black := [[0,1,21],[3,4,22],[6,7,23],[2,5,8],[11,14,26],
    [12,13,25],[9,10,24],[17,20,29],[18,19,28],[15,16,27]]

def wires : List (Fin 30) := [21,22,23,24,25,26,27,28,29]
def out : Label → Fin 30 := pin 2 5 8
def code (i : Fin 6) :=
  [1073009585,1073009550,1072999822,1072999542,1072376950,1072377265].getD i.val 0
def step (i j : Fin 6) := Near i.val j.val
def adj (i j : Fin 6) := decide (i.val+1 = j.val ∨ j.val+1 = i.val)

theorem good : g.Good := by
  unfold Graph.Good cover triples simple thin
  decide +kernel

theorem census :
    Check.certify g wires (sweep g) (List.ofFn (fun i : Fin 6 => i) |>.map code) = true := by
  decide +kernel

def atlas : Atlas g wires (Fin 6) step :=
  Check.table (rs := sweep g) (ids := List.ofFn (fun i : Fin 6 => i)) code adj
    good.regular (by decide +kernel) census
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ => decide_eq_true_eq.to_iff)

theorem out_label (i) : atlas.tour i ∘ out = signal (colour (half i.val)) := by
  exact funext (show ∀ j, Check.read (code i) (out j) = signal (colour (half i.val)) j from
    (by revert i; decide +kernel))

#print axioms census
#print axioms atlas
#print axioms out_label
end Driver

namespace Rotor

def g : Graph (Fin 45) where
  white := [[1,6,9],[0,2,40],[3,4,41],[5,7,37],[8,10,38],
    [12,15,18],[11,13,35],[14,16,34],[17,19,36],[20,21,42],
    [23,26,31],[22,24,43],[25,27,39],[28,29,44],[30,32,33]]
  black := [[0,1,33],[2,3,34],[5,6,35],[8,9,36],[4,7,10],
    [11,12,37],[14,15,38],[17,18,39],[19,20,40],[13,16,21],
    [22,23,41],[25,26,42],[27,28,43],[30,31,44],[24,29,32]]

def wires : List (Fin 45) := [33,34,35,36,37,38,39,40,41,42,43,44]
def inp : Label → Fin 45 := pin 1 6 9
def mid : Label → Fin 45 := pin 13 16 21
def out : Label → Fin 45 := pin 24 29 32
def middle (i : Ring) := colour (i.1.val + (i.2.val+2)/4)
def code (i : Ring) :=
  [35182969982665,35182554746569,35182554674889,35177622173385,
   35177622173238,35182969910838,35182968288822,35182553052726,
   35182553051606,35177620550102,35177622243798,35182969981398].getD (4*i.1.val+i.2.val) 0
local instance (i j : Ring) : Decidable (tick i j) := by unfold tick Near; infer_instance
def adj (i j : Ring) := decide (tick i j)

theorem good : g.Good := by
  unfold Graph.Good cover triples simple thin
  decide +kernel

theorem census : Check.certify g wires (sweep g) ((pairs 3 4).map code) = true := by
  decide +kernel

def atlas : Atlas g wires Ring tick :=
  Check.table (rs := sweep g) (ids := pairs 3 4) code adj
    good.regular (by decide +kernel) census
    (by simp only [Prod.forall]; decide +kernel)
    (by simp only [Prod.forall]; decide +kernel)
    (by simp only [Prod.forall]; decide +kernel)
    (fun _ _ => decide_eq_true_eq.to_iff)

theorem in_label (i) : atlas.tour i ∘ inp = signal i.1 := by
  exact funext (show ∀ j, Check.read (code i) (inp j) = signal i.1 j from
    (by revert i; simp only [Prod.forall]; decide +kernel))

theorem mid_label (i) : atlas.tour i ∘ mid = signal (middle i) := by
  exact funext (show ∀ j, Check.read (code i) (mid j) = signal (middle i) j from
    (by revert i; simp only [Prod.forall]; decide +kernel))

theorem out_label (i) : atlas.tour i ∘ out = signal (output i) := by
  exact funext (show ∀ j, Check.read (code i) (out j) = signal (output i) j from
    (by revert i; simp only [Prod.forall]; decide +kernel))

#print axioms census
#print axioms atlas
#print axioms in_label
#print axioms mid_label
#print axioms out_label
end Rotor

namespace Cable

/- Cap [0,1,2], copy of the displaced black vertex [0,1,3].
Edges 2,3 are the connectors; 4..11 are the edges of K₃,₃ minus 01. -/
def adapter : Shore (Fin 12) where
  white := [[0,1,3],[2,4,5],[6,8,9],[7,10,11]]
  black := [[3,6,7],[4,8,10],[5,9,11]]
  port := pin 0 1 2

abbrev Index := Fin 2 × Phase
def code (i : Index) := [2974,3678,1966,3438,2973,3677,1965,3437].getD (4*i.1.val+i.2.val) 0
def label (i : Fin 2) : Label := ⟨i.val,by omega⟩
def step (i j : Index) := Cart (· ≠ ·) (· ≠ ·) i j
def adj (i j : Index) := decide ((i.1 ≠ j.1 ∧ i.2 = j.2) ∨ (i.1 = j.1 ∧ i.2 ≠ j.2))

theorem reg : adapter.close.Regular := by unfold Graph.Regular cover triples; decide +kernel
theorem inside : simple adapter.white adapter.black := by unfold simple thin; decide +kernel

def atlas : Atlas adapter.close [] Index step :=
  Check.table (rs := sweep adapter.close) (ids := pairs 2 4) code adj
    reg (by decide +kernel) (by decide +kernel)
    (by simp only [Prod.forall]; decide +kernel)
    (by simp only [Prod.forall]; decide +kernel)
    (by simp only [Prod.forall]; decide +kernel)
    (fun _ _ => decide_eq_true_eq.to_iff)

theorem cap_label (i) : atlas.tour i ∘ adapter.port = signal (label i.1) := by
  exact funext (show ∀ j, Check.read (code i) (adapter.port j) = signal (label i.1) j from
    (by revert i; simp only [Prod.forall]; decide +kernel))

#print axioms atlas
#print axioms cap_label
end Cable
end Exchange.Seam
