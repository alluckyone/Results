import Std

namespace Toeplitz

def Adj (a x y : Nat) : Prop :=
  x+a = y ∨ y+a = x ∨ x+(a+1) = y ∨ y+(a+1) = x

theorem adj_symm {a x y : Nat} (h : Adj a x y) : Adj a y x := by
  unfold Adj at *
  omega

theorem adj_translate {a x y : Nat} (n : Nat) (h : Adj a x y) :
    Adj a (n+x) (n+y) := by
  unfold Adj at *
  omega

/-- Consecutive adjacency followed by the closing edge to `target`. -/
def Route (a target : Nat) (start : Nat) : List Nat → Prop
  | [] => Adj a start target
  | y::ys => Adj a start y ∧ Route a target y ys

/-- The complete vertex set, exactly once, with the closing edge checked. -/
def Hamiltonian (a n : Nat) : Prop :=
  ∃ start tail, 3 ≤ n ∧ (start::tail).Nodup ∧
    (∀ v, v ∈ start::tail ↔ v < n) ∧ Route a start start tail

/-- Vertices after `a-d` in the modular seed, alternating high and low. -/
def modularTail (a : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => (a+1+(a-(d+1))) :: (a-d) :: modularTail a d

theorem modular_members (a d v : Nat) (hd : d ≤ a) :
    v ∈ modularTail a d ↔ (a-d < v ∧ v ≤ a) ∨
      (a+1+(a-d) ≤ v ∧ v ≤ 2*a) := by
  induction d with
  | zero => simp [modularTail]; omega
  | succ d ih =>
    rw [modularTail]
    simp only [List.mem_cons]
    rw [ih (by omega)]
    omega

theorem modular_nodup (a d : Nat) (hd : d ≤ a) : (modularTail a d).Nodup := by
  induction d with
  | zero => simp [modularTail]
  | succ d ih =>
    rw [modularTail]
    simp only [List.nodup_cons, List.mem_cons]
    have H : d ≤ a := by omega
    rw [modular_members a d _ H, modular_members a d _ H]
    exact ⟨by omega, by omega, ih H⟩

theorem modular_route (a d : Nat) (hd : d ≤ a) :
    Route a 0 (a-d) (modularTail a d) := by
  induction d with
  | zero => simp [modularTail, Route, Adj]
  | succ d ih =>
    simp only [modularTail, Route]
    exact ⟨by unfold Adj; omega, by unfold Adj; omega, ih (by omega)⟩

theorem modular_seed (a : Nat) (ha : 1 ≤ a) : Hamiltonian a (2*a+1) := by
  have hroute := modular_route a a (Nat.le_refl a)
  rw [Nat.sub_self] at hroute
  refine ⟨0, modularTail a a, by omega, ?_, ?_, hroute⟩
  · rw [List.nodup_cons, modular_members a a 0 (Nat.le_refl a)]
    exact ⟨by omega, modular_nodup a a (Nat.le_refl a)⟩
  · intro v
    rw [List.mem_cons, modular_members a a v (Nat.le_refl a)]
    omega

/-- Right-hand side of the theorem in the paper; no proof is asserted here. -/
def Predicted (a n : Nat) : Prop :=
  if a = 1 then n ≥ 3 else
    let m := 2*a+1
    (n % m = 0 ∧ 1 ≤ n/m) ∨
      (n % m ≠ 0 ∧ a ≤ n/m ∧ ¬ (3 ≤ a ∧ n = 2*a*(a+1)))

theorem fewer_than_three (a n : Nat) (hn : n < 3) : ¬ Hamiltonian a n := by
  rintro ⟨_, _, h, _, _, _⟩
  omega

#print axioms modular_seed


theorem route_snoc (a t x y : Nat) (l : List Nat) :
    Route a t x (l ++ [y]) ↔ Route a y x l ∧ Adj a y t := by
  induction l generalizing x with
  | nil => simp [Route]
  | cons z zs ih => simp only [List.cons_append, Route, ih]; constructor
                    · rintro ⟨h, h', h''⟩; exact ⟨⟨h,h'⟩,h''⟩
                    · rintro ⟨⟨h,h'⟩,h''⟩; exact ⟨h,h',h''⟩

theorem route_reverse (a t x : Nat) (l : List Nat) (h : Route a t x l) :
    Route a x t l.reverse := by
  induction l generalizing x with
  | nil => exact adj_symm h
  | cons z zs ih =>
    change Adj a x z ∧ Route a t z zs at h
    rw [List.reverse_cons, route_snoc]
    exact ⟨ih z h.2, adj_symm h.1⟩

theorem route_map_add (a t x n : Nat) (l : List Nat) (h : Route a t x l) :
    Route a (n+t) (n+x) (l.map (n+·)) := by
  induction l generalizing x with
  | nil => exact adj_translate n h
  | cons z zs ih => exact ⟨adj_translate n h.1, ih z h.2⟩

theorem route_append (a t x z : Nat) (l r : List Nat)
    (h : Route a z x l) (h' : Route a t z r) :
    Route a t x (l ++ z::r) := by
  induction l generalizing x with
  | nil => exact ⟨h,h'⟩
  | cons y ys ih => exact ⟨h.1, ih y h.2⟩

theorem route_retarget (a t x : Nat) (p l : List Nat)
    (h : Route a t x (p ++ l)) :
    ∃ z, Route a t z l ∧ (z=x ∨ z ∈ p) ∧
      (∀ end' : Nat, Route a end' z l → Route a end' x (p ++ l)) := by
  induction p generalizing x with
  | nil => exact ⟨x,h,Or.inl rfl,fun _ hh => hh⟩
  | cons y ys ih =>
    change Adj a x y ∧ Route a t y (ys ++ l) at h
    obtain ⟨z,hz,hm,hf⟩ := ih y h.2
    refine ⟨z,hz,Or.inr ?_,fun t' hh => ⟨h.1,hf t' hh⟩⟩
    rcases hm with rfl|hm
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ hm

theorem cycle_step (a x y : Nat) (l : List Nat) (h : Route a x x (y::l)) :
    Route a y y (l ++ [x]) :=
  (route_snoc a y y x l).2 ⟨h.2,h.1⟩

theorem rotate_nodup {l r : List Nat} (h : (l ++ r).Nodup) : (r ++ l).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_append] at *
  exact ⟨h.2.1,h.1, fun a ha b hb eq => h.2.2 b hb a ha eq.symm⟩

def Witness (a n x : Nat) (l : List Nat) : Prop :=
  (x::l).Nodup ∧ (∀ v, v ∈ x::l ↔ v < n) ∧ Route a x x l

theorem cycle_step_witness (a n x y : Nat) (l : List Nat)
    (h : Witness a n x (y::l)) : Witness a n y (l ++ [x]) := by
  refine ⟨?_, ?_, cycle_step a x y l h.2.2⟩
  · exact rotate_nodup (l := [x]) (r := y::l) h.1
  · intro v
    have H := h.2.1 v
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at *
    simpa [or_left_comm, or_comm, or_assoc] using H

theorem rotate_to (a n x v : Nat) (p l : List Nat)
    (h : Witness a n x (p ++ v::l)) :
    ∃ k, Witness a n v k := by
  induction p generalizing x l with
  | nil => exact ⟨l++[x],cycle_step_witness a n x v l h⟩
  | cons y p ih =>
    have H := cycle_step_witness a n x y (p ++ v::l) h
    have H' : Witness a n y (p ++ v::(l++[x])) := by
      simpa only [List.append_assoc, List.cons_append] using H
    exact ih y (l++[x]) H'

theorem witness_at (a n v : Nat) (hv : v < n) (h : Hamiltonian a n) :
    ∃ l, Witness a n v l := by
  obtain ⟨x,l,_,hd,hm,hr⟩ := h
  rcases List.mem_cons.1 ((hm v).2 hv) with rfl|hl
  · exact ⟨l,hd,hm,hr⟩
  · obtain ⟨p,r,h⟩ := List.append_of_mem hl
    subst l
    exact rotate_to a n x v p r ⟨hd,hm,hr⟩

theorem reverse_witness (a n x : Nat) (l : List Nat)
    (h : Witness a n x l) : Witness a n x l.reverse := by
  obtain ⟨hd,hm,hr⟩ := h
  refine ⟨?_, ?_, route_reverse a x x l hr⟩
  · simp only [List.nodup_cons, List.mem_reverse] at *
    exact ⟨hd.1, List.pairwise_reverse.2 (hd.2.imp (fun neq eq => neq eq.symm))⟩
  · intro v
    simpa only [List.mem_cons, List.mem_reverse] using hm v

#print axioms witness_at


theorem top_neighbor (a n y : Nat) (ha : 1 ≤ a) (hy : y<n)
    (h : Adj a (n-1) y) : y = n-1-a ∨ y = n-1-(a+1) := by
  unfold Adj at h
  omega

/-- Orient any Hamiltonian cycle so that the mandatory short edge is its closing edge. -/
theorem witness_top_short (a n : Nat) (ha : 1 ≤ a) (h : Hamiltonian a n) :
    ∃ l, Witness a n (n-1) (l ++ [n-1-a]) := by
  have hn : 3 ≤ n := by obtain ⟨_,_,hh,_,_,_⟩ := h; exact hh
  obtain ⟨t,ht⟩ := witness_at a n (n-1) (by omega) h
  cases t with
  | nil =>
    have H := (ht.2.1 0).2 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at H
    omega
  | cons y r =>
    have hrn : r ≠ [] := by
      intro hh
      subst r
      have h0 := (ht.2.1 0).2 (by omega)
      have h1 := (ht.2.1 1).2 (by omega)
      have h2 := (ht.2.1 2).2 (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
      omega
    let z := r.getLast hrn
    have hz : z ∈ r := List.getLast_mem hrn
    have hsplit : r.dropLast ++ [z] = r := List.dropLast_concat_getLast hrn
    have H : Witness a n (n-1) ((y::r.dropLast) ++ [z]) := by
      simpa only [List.cons_append, hsplit] using ht
    have hylt := (ht.2.1 y).1 (by simp)
    have hzlt := (ht.2.1 z).1 (by simp [hz])
    have hy := top_neighbor a n y ha hylt ht.2.2.1
    have hz' := top_neighbor a n z ha hzlt
      (adj_symm ((route_snoc a (n-1) (n-1) z (y::r.dropLast)).1 H.2.2).2)
    have hne : y ≠ z := by
      intro e
      have hy' := (List.nodup_cons.1 (List.nodup_cons.1 ht.1).2).1
      exact hy' (e ▸ hz)
    by_cases hzshort : z = n-1-a
    · exact ⟨y::r.dropLast, hzshort ▸ H⟩
    · have E : y = n-1-a := by omega
      refine ⟨r.reverse, ?_⟩
      simpa only [List.reverse_cons, E] using reverse_witness a n (n-1) (y::r) ht

def modularOpen (a : Nat) : Nat → List Nat
  | 0 => []
  | 1 => [a+1+(a-1)]
  | d+2 => (a+1+(a-(d+2))) :: (a-(d+1)) :: modularOpen a (d+1)

theorem modularOpen_split (a d : Nat) (hd : 0 < d) :
    modularOpen a d ++ [a] = modularTail a d := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => simp [modularOpen, modularTail]
    | succ d => simp only [modularOpen, List.cons_append, modularTail, ih (by omega)]

theorem modularOpen_route (a d : Nat) (hd : d ≤ a) (hd' : 0 < d) :
    Route a a (a-d) (modularOpen a d) := by
  have H := modular_route a d hd
  rw [← modularOpen_split a d hd'] at H
  exact ((route_snoc a 0 (a-d) a (modularOpen a d)).1 H).1

theorem extend_modular (a n : Nat) (ha : 1 ≤ a) (h : Hamiltonian a n) :
    Hamiltonian a (n+(2*a+1)) := by
  have hn : 3 ≤ n := by obtain ⟨_,_,hh,_,_,_⟩ := h; exact hh
  obtain ⟨l, hd, hm, hr⟩ := witness_top_short a n ha h
  let old := l ++ [n-1-a]
  let fresh := (0::modularTail a a).map (n+·)
  have E : fresh = n :: (modularOpen a a).map (n+·) ++ [n+a] := by
    simp only [fresh, List.map_cons, Nat.add_zero, ← modularOpen_split a a ha,
      List.map_append, List.map_cons, List.map_nil, List.cons_append]
  have oldPart := ((route_snoc a (n-1) (n-1) (n-1-a) l).1 hr).1
  have hN1 : Adj a (n-1-a) n := by
    have H : 0+a ≤ n-1 := by
      have hy := (hm (n-1-a)).1 (by simp)
      have wf := ((route_snoc a (n-1) (n-1) (n-1-a) l).1 hr).2
      unfold Adj at wf
      omega
    unfold Adj
    omega
  have hN2 : Adj a (n+a) (n-1) := by unfold Adj; omega
  have hR := route_map_add a a (a-a) n (modularOpen a a) (modularOpen_route a a (by omega) ha)
  simp only [Nat.sub_self, Nat.add_zero] at hR
  have hFresh : Route a (n-1) n ((modularOpen a a).map (n+·) ++ [n+a]) :=
    (route_snoc a (n-1) n (n+a) _).2 ⟨hR,hN2⟩
  have hFull : Route a (n-1) (n-1) (old ++ fresh) := by
    change Route a (n-1) (n-1) ((l ++ [n-1-a]) ++ fresh)
    rw [E, List.append_assoc]
    exact route_append a (n-1) (n-1) (n-1-a) l _
      oldPart ⟨hN1,hFresh⟩
  have hfmem : ∀ v, v ∈ fresh ↔ n ≤ v ∧ v < n+(2*a+1) := by
    intro v
    simp only [fresh, List.mem_map, List.mem_cons, modular_members a a _ (Nat.le_refl a)]
    constructor
    · rintro ⟨w,hw,rfl⟩
      omega
    · intro hv
      exact ⟨v-n, by omega, by omega⟩
  refine ⟨n-1,old++fresh,by omega,?_,?_,hFull⟩
  · change (((n-1)::old) ++ fresh).Nodup
    unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨hd, ?_, ?_⟩
    · simp only [fresh, List.pairwise_map]
      have hb : (0::modularTail a a).Nodup := by
        rw [List.nodup_cons, modular_members a a 0 (Nat.le_refl a)]
        exact ⟨by omega,modular_nodup a a (Nat.le_refl a)⟩
      exact hb.imp (fun h' e => h' (by omega))
    · intro x hx y hy eq
      have L := (hm x).1 hx
      have R := (hfmem y).1 hy
      omega
  · intro v
    change v ∈ ((n-1)::old) ++ fresh ↔ _
    rw [List.mem_append, hm v, hfmem v]
    omega

theorem modular_multiples (a k : Nat) (ha : 1 ≤ a) :
    Hamiltonian a ((k+1)*(2*a+1)) := by
  induction k with
  | zero => simpa using modular_seed a ha
  | succ k ih =>
    simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using extend_modular a _ ha ih

#print axioms extend_modular
#print axioms modular_multiples


theorem two_neighbors (a n x : Nat) (hx : x < n) (h : Hamiltonian a n) :
    ∃ y z, y < n ∧ z < n ∧ y ≠ z ∧ Adj a x y ∧ Adj a x z := by
  have hn : 3 ≤ n := by obtain ⟨_,_,H,_,_,_⟩ := h; exact H
  obtain ⟨t,ht⟩ := witness_at a n x hx h
  cases t with
  | nil =>
    have h0 := (ht.2.1 0).2 (by omega)
    have h1 := (ht.2.1 1).2 (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h0 h1
    omega
  | cons y r =>
    have hrn : r ≠ [] := by
      intro hh
      subst r
      have h0 := (ht.2.1 0).2 (by omega)
      have h1 := (ht.2.1 1).2 (by omega)
      have h2 := (ht.2.1 2).2 (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
      omega
    let z := r.getLast hrn
    have hz : z ∈ r := List.getLast_mem hrn
    have hsplit : r.dropLast ++ [z] = r := List.dropLast_concat_getLast hrn
    have H : Witness a n x ((y::r.dropLast) ++ [z]) := by
      simpa only [List.cons_append, hsplit] using ht
    refine ⟨y,z,(ht.2.1 y).1 (by simp),(ht.2.1 z).1 (by simp [hz]),?_,ht.2.2.1,?_⟩
    · intro e
      exact (List.nodup_cons.1 (List.nodup_cons.1 ht.1).2).1 (e ▸ hz)
    · exact adj_symm ((route_snoc a x x z (y::r.dropLast)).1 H.2.2).2

def nextMod (a x : Nat) : Nat := if x < a then x+a+1 else x-a
def prevMod (a x : Nat) : Nat := if x ≤ a then x+a else x-(a+1)

theorem modular_two_possible (a x y : Nat)
    (_ha : 1 ≤ a) (_hx : x ≤ 2*a) (hy : y ≤ 2*a) (h : Adj a x y) :
    y = nextMod a x ∨ y = prevMod a x := by
  unfold nextMod prevMod Adj at *
  split <;> split <;> omega

theorem short_prefix_closed (a n x : Nat) (ha : 1 ≤ a)
    (hn : n ≤ 2*a+1) (hx : x < n) (h : Hamiltonian a n) :
    nextMod a x < n := by
  obtain ⟨y,z,hy,hz,hyz,hy',hz'⟩ := two_neighbors a n x hx h
  have Y := modular_two_possible a x y ha (by omega) (by omega) hy'
  have Z := modular_two_possible a x z ha (by omega) (by omega) hz'
  omega

theorem no_cycle_below_period (a n : Nat) (ha : 1 ≤ a) (hn : n < 2*a+1) :
    ¬ Hamiltonian a n := by
  intro h
  have h3 : 3 ≤ n := by obtain ⟨_,_,H,_,_,_⟩ := h; exact H
  have H (x : Nat) (hx : x < n) : nextMod a x < n :=
    short_prefix_closed a n x ha (by omega) hx h
  have low : ∀ x, x ≤ a → x < n := by
    intro x hx
    induction x with
    | zero => omega
    | succ x ih =>
      have X : x < n := ih (by omega)
      have Y := H x X
      have E : nextMod a x = x+a+1 := if_pos (by omega)
      rw [E] at Y
      have Z := H (x+a+1) Y
      have E' : nextMod a (x+a+1) = x+1 := by
        simp only [nextMod, if_neg (by omega : ¬ x+a+1 < a)]
        omega
      rwa [E'] at Z
  have L := low (a-1) (by omega)
  have K := H (a-1) L
  simp only [nextMod, if_pos (by omega : a-1 < a)] at K
  omega

theorem a1_from_three (n : Nat) : 3 ≤ n → Hamiltonian 1 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases H : n < 6
    · have C : n=3 ∨ n=4 ∨ n=5 := by omega
      rcases C with rfl|rfl|rfl
      · exact modular_seed 1 (by decide)
      · refine ⟨0,[1,3,2],by decide,by decide,?_,by simp [Route, Adj]⟩
        intro v
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
      · refine ⟨0,[2,4,3,1],by decide,by decide,?_,by simp [Route, Adj]⟩
        intro v
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
    · have K := extend_modular 1 (n-3) (by decide) (ih (n-3) (by omega) (by omega))
      have E : (n-3)+(2*1+1)=n := by omega
      rwa [E] at K

theorem a1_iff (n : Nat) : Hamiltonian 1 n ↔ 3 ≤ n := by
  exact ⟨fun ⟨_,_,h,_,_,_⟩ => h, a1_from_three n⟩

#print axioms no_cycle_below_period
#print axioms a1_iff


theorem extend_many (a n k : Nat) (ha : 1 ≤ a) (h : Hamiltonian a n) :
    Hamiltonian a (n+k*(2*a+1)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      using extend_modular a _ ha ih

theorem quotient_normal (a q r : Nat) (hr : r < 2*a+1) :
    let n := q*(2*a+1)+r
    n/(2*a+1)=q ∧ n%(2*a+1)=r := by
  dsimp
  rw [Nat.add_comm, Nat.mul_comm q, Nat.add_mul_div_left _ _ (by omega : 0 < 2*a+1),
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem central_eq (a : Nat) : 2*a*(a+1) = a*(2*a+1)+a := by
  simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm a 2]
  omega

/-- The unresolved inputs to the top-level theorem. Each obligation is stated
    on the actual graph, not on an unspecified model or certificate. -/
structure CoreObligations : Prop where
  belowCritical : ∀ a q r : Nat, 2 ≤ a → 1 ≤ q → q < a → 0 < r → r < 2*a+1 →
    ¬ Hamiltonian a (q*(2*a+1)+r)
  centralHole : ∀ a : Nat, 3 ≤ a → ¬ Hamiltonian a (2*a*(a+1))
  signedSeeds : ∀ a r : Nat, 2 ≤ a → 0 < r → r < 2*a+1 → r ≠ a →
    Hamiltonian a (a*(2*a+1)+r)
  laterCentral : ∀ a : Nat, 3 ≤ a → Hamiltonian a (2*a*(a+1)+(2*a+1))

theorem central_two : Hamiltonian 2 12 := by
  refine ⟨0,[2,5,7,10,8,11,9,6,4,1,3],by decide,by decide,?_,by simp [Route, Adj]⟩
  intro v
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem classification_of_core (core : CoreObligations) (a n : Nat) (ha : 1 ≤ a) :
    Hamiltonian a n ↔ Predicted a n := by
  by_cases ha1 : a = 1
  · subst a
    simpa only [Predicted, ↓reduceIte] using a1_iff n
  have h2 : 2 ≤ a := by omega
  simp only [Predicted, if_neg ha1]
  let m := 2*a+1
  let q := n/m
  let r := n%m
  have hr : r<m := Nat.mod_lt n (by simp [m])
  have hn : n = q*m+r := by
    have H := Nat.mod_add_div n m
    rw [Nat.mul_comm m (n/m), Nat.add_comm] at H
    exact H.symm
  change Hamiltonian a n ↔
    (r=0 ∧ 1 ≤ q) ∨ (r ≠ 0 ∧ a ≤ q ∧ ¬ (3 ≤ a ∧ n=2*a*(a+1)))
  constructor
  · intro H
    have hq0 : 1 ≤ q := by
      by_cases h : q = 0
      · have hh : n < 2*a+1 := by rw [hn]; simpa [h,m] using hr
        exact False.elim (no_cycle_below_period a n ha hh H)
      · exact Nat.pos_of_ne_zero h
    by_cases hr0 : r = 0
    · exact Or.inl ⟨hr0,hq0⟩
    · refine Or.inr ⟨hr0,?_,?_⟩
      · by_cases hqa : q<a
        · exact False.elim (core.belowCritical a q r h2 hq0 hqa (by omega) hr (hn ▸ H))
        · omega
      · rintro ⟨h3,hc⟩
        exact core.centralHole a h3 (hc ▸ H)
  · rintro (⟨hr0,hq⟩|⟨hr0,hqa,hex⟩)
    · have E : n = (q-1+1)*m := by
        have eq : q-1+1=q := by omega
        simpa [eq,hr0] using hn
      rw [E]
      exact modular_multiples a (q-1) ha
    · by_cases hra : r=a
      · have E : n = q*m+a := by simpa [hra] using hn
        by_cases ha2 : a=2
        · have eq : 2*a*(a+1) = 12 := by rw [ha2]
          have hC : Hamiltonian a (2*a*(a+1)) := by rw [ha2]; exact central_two
          have H := extend_many a (2*a*(a+1)) (q-2) ha hC
          have eq' : 2*a*(a+1)+(q-2)*(2*a+1) = n := by
            rw [eq, show 2*a+1=5 by rw [ha2]]
            have E' : n=q*5+2 := by simpa [m,ha2] using E
            omega
          rwa [eq'] at H
        · have ha3 : 3≤a := by omega
          have hqa' : a+1 ≤ q := by
            by_cases h : q=a
            · exact False.elim (hex ⟨ha3, by simpa [h, m, central_eq] using E⟩)
            · omega
          have H := extend_many a (2*a*(a+1)+m) (q-(a+1)) ha (core.laterCentral a ha3)
          have eq : 2*a*(a+1)+m+(q-(a+1))*(2*a+1) = n := by
            rw [E,central_eq]
            change a*m+a+m+(q-(a+1))*m=q*m+a
            have K : (a+1+(q-(a+1)))*m=q*m := congrArg (·*m) (by omega)
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at K
            omega
          rwa [eq] at H
      · have H := extend_many a (a*m+r) (q-a) ha
          (core.signedSeeds a r h2 (by omega) hr hra)
        have eq : a*m+r+(q-a)*(2*a+1) = n := by
          rw [hn]
          change a*m+r+(q-a)*m=q*m+r
          have K : (a+(q-a))*m=q*m := congrArg (·*m) (by omega)
          rw [Nat.add_mul] at K
          omega
        rwa [eq] at H

#print axioms classification_of_core

end Toeplitz
