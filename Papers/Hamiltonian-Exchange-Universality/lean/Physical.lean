import Components
import Indexing

namespace Exchange

/-- The image contains every legal vertex, and adjacency is reflected
as well as preserved. The map is defined even at illegal vertices. -/
structure Realizes {α β : Type} (P : α → Prop) (R : α → α → Prop)
    (Q : β → Prop) (S : β → β → Prop) (f : α → β) : Prop where
  legal : ∀ x, Q (f x) ↔ P x
  inj : ∀ x y, f x = f y → x = y
  onto : ∀ z, Q z → ∃ x, f x = z
  edge : ∀ x y, S (f x) (f y) ↔ R x y

namespace Realizes
variable {α β : Type} {P : α → Prop} {R : α → α → Prop}
    {Q : β → Prop} {S : β → β → Prop} {f : α → β}
    (A : Realizes P R Q S f) {x y : α} {n : Nat}
include A

theorem walk : Walk Q S (f x) (f y) n ↔ Walk P R x y n := by
  refine ⟨?_,fun w => w.lift f (fun a => (A.legal a).mpr) (fun r => (A.edge _ _).mpr r)⟩
  suffices ∀ {u v}, Walk Q S u v n → ∀ a b, f a = u → f b = v → Walk P R a b n from
    fun w => this w x y rfl rfl
  intro u v w
  induction w with
  | nil h =>
    rintro a b rfl e
    obtain rfl := A.inj _ _ e
    exact .nil ((A.legal _).mp h)
  | cons h step t ih =>
    rintro a b rfl rfl
    obtain ⟨c,rfl⟩ := A.onto _ t.start
    exact .cons ((A.legal _).mp h) ((A.edge _ _).mp step) (ih c b rfl rfl)

theorem budget : Within Q S (f x) (f y) n ↔ Within P R x y n := by
  simp only [Within,A.walk]
end Realizes

namespace Network
variable {ι : Type} (G : Network ι) {s k : Nat}

/-- Discharge the numerical contraction hypothesis of `representation`
by counting actual connected components, independently of the traces. -/
theorem contraction (s : Nat) (z : Active ι (G.Slot s)) :
    2^(G.embed s z).count =
      Circuits.colourings false (G.formula.boxes z.1) +
      Circuits.colourings true (G.formula.boxes z.1) := by
  rw [CNF.labels,active_count]

theorem protected_wires (F : G.Factor s) (limit : s = 0 ∨ k ≤ s) (h : F.count ≤ k) :
    ∀ w, F.live w = true := by
  rcases limit with rfl|l
  · exact F.plain_live
  intro w
  cases e : F.live w with
  | true => rfl
  | false =>
    have b := List.length_pos_iff.mpr (List.ne_nil_of_mem ((F.absent w).mpr e))
    have p := Nat.mul_le_mul_left s b
    rw [Nat.mul_one] at p
    have := F.paid
    omega

def allowed (s k : Nat) (F : G.Factor s) := F.count ≤ k

/-- Every low-ceiling factor, with unrestricted choices on all s
blocks of every wire. A single exchange is exactly a Cartesian edge. -/
theorem cubic (hk : 1 ≤ k) (hs : k ≤ s) :
    Realizes (fun z => G.formula.bad z.1 ≤ (k-1)/2) (Cart One One)
      (G.allowed s k) Factor.move (G.embed s) where
  legal z := by rw [allowed,active_count,threshold hk]
  inj x y e := by
    obtain ⟨a,b⟩ := (G.faithful _ _ _).mp e
    exact Prod.ext a (b (by omega))
  onto F h := by
    obtain ⟨b,e⟩ := F.decode (G.protected_wires _ (.inr hs) h)
    exact ⟨(F.bit,b),e⟩
  edge x y := G.exchange_iff _ _ _ (by omega)

def fixed (s : Nat) (b : G.Slot s → Fin 4) (x : Bits ι) := G.embed s (x,b)

private theorem plain_onto (F : G.Factor 0) (b : G.Slot 0 → Fin 4) :
    G.fixed 0 b F.bit = F := by
  obtain ⟨t,e⟩ := F.decode F.plain_live
  exact ((G.faithful 0 (F.bit,b) (F.bit,t)).mpr ⟨rfl,by omega⟩).trans e

theorem fixed_move (s : Nat) (b : G.Slot s → Fin 4) (x y : Bits ι) :
    (G.fixed s b x).move (G.fixed s b y) ↔ One x y := by
  have loop : ¬One b b := by rintro ⟨_,h,_⟩; exact h rfl
  rw [fixed,fixed,G.exchange_iff s (x,b) (y,b) (fun _ => rfl)]
  simp [Cart,loop]

theorem subcubic (hk : 1 ≤ k) (b : G.Slot 0 → Fin 4) :
    Realizes (fun x => G.formula.bad x ≤ (k-1)/2) One
      (G.allowed 0 k) Factor.move (G.fixed 0 b) where
  legal x := by rw [allowed,fixed,active_count,threshold hk]
  inj x y e := ((G.faithful 0 (x,b) (y,b)).mp e).1
  onto F _ := ⟨F.bit,G.plain_onto F b⟩
  edge := G.fixed_move 0 b

theorem whole_cube (b : G.Slot 0 → Fin 4) :
    Realizes (fun _ => True) One (fun _ => True) Factor.move (G.fixed 0 b) where
  legal _ := Iff.rfl
  inj x y e := ((G.faithful 0 (x,b) (y,b)).mp e).1
  onto F _ := ⟨F.bit,G.plain_onto F b⟩
  edge := G.fixed_move 0 b

theorem distance (hk : 1 ≤ k) (limit : s = 0 ∨ k ≤ s)
    (x y : Bits ι) (b : G.Slot s → Fin 4) (m : Nat) :
    Within (G.allowed s k) Factor.move (G.fixed s b x) (G.fixed s b y) m ↔
      Within (fun a => G.formula.bad a ≤ (k-1)/2) One x y m := by
  rcases limit with rfl|hs
  · exact (G.subcubic hk b).budget
  · rw [fixed,fixed,(G.cubic hk hs).budget]
    exact isometry (fun _ h => h) (fun _ h => h)

/-- No geometric premises remain in the peak inequalities below. -/
noncomputable def physical (s : Nat) (b : G.Slot s → Fin 4) : Model G.formula s (G.Factor s) where
  count := Factor.count
  step := Factor.move
  read := Factor.read
  lift := G.fixed s b
  outs F := F.missing.map Sigma.fst
  blank := Factor.blank
  paid F := by rw [List.length_map]; exact F.paid
  compatible := Factor.compatible
  reads x := by
    rw [fixed,read_embed]
    exact fun _ _ e => Option.some.inj e
  active x := G.active_count s (x,b)
  move := fun h => (G.fixed_move s b _ _).mpr h

def peak (s : Nat) (b : G.Slot s → Fin 4) (x y : Bits ι) :=
  Feasible Factor.count Factor.move (G.fixed s b x) (G.fixed s b y)

variable [DecidableEq ι] {B ρ π : Nat} {x y : Bits ι}

theorem sandwich (b : G.Slot s → Fin 4) (bound : ∀ i, G.formula.vars.count i ≤ B)
    (pos : 0 < B) (depth : 0 < s) (lo : Minimum (Feasible G.formula.bad One x y) ρ)
    (hi : Minimum (G.peak s b x y) π) :
    B + min (2*B) s * ρ ≤ B*π ∧ π ≤ 1+2*ρ :=
  (G.physical s b).sandwich G.finite bound pos depth lo hi

theorem exact_peak (b : G.Slot s → Fin 4) (bound : ∀ i, G.formula.vars.count i ≤ B)
    (pos : 0 < B) (depth : 2*B ≤ s) (lo : Minimum (Feasible G.formula.bad One x y) ρ) :
    Minimum (G.peak s b x y) (1+2*ρ) :=
  (G.physical s b).exact_peak G.finite bound pos depth lo

#print axioms Exchange.Realizes.walk
#print axioms contraction
#print axioms protected_wires
#print axioms cubic
#print axioms subcubic
#print axioms whole_cube
#print axioms distance
#print axioms sandwich
#print axioms exact_peak
end Network
end Exchange
