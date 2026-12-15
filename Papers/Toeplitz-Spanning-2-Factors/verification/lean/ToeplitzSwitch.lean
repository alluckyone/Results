import Std

namespace ToeplitzSwitch

def moveSign (x y : Int) : Int := if x<y then 1 else -1

def signedHeight (x y : Int) : Int := if x<y then x else -x

def Feasible {V : Type} (E : V→V→Prop) (f : V→Int) : Prop :=
  ∀ x y,E x y → f x+f y= -2 ∨ f x+f y=2

noncomputable def update {V : Type} (f g : V→Int) (x : V) (y : V) : Int := by
  classical
  exact if y=x then f y+4*moveSign (f y) (g y) else f y

/-- A coordinate that prevents a step is itself discrepant, and the
desired-direction signed height drops by exactly two. -/
theorem blocker (fu gu fv gv : Int) (hne : fu≠gu)
    (cong : fu%4=gu%4) (hf : fu+fv= -2 ∨ fu+fv=2)
    (hg : gu+gv= -2 ∨ gu+gv=2)
    (bad : ¬ (fu+4*moveSign fu gu+fv= -2 ∨ fu+4*moveSign fu gu+fv=2)) :
    fv≠gv ∧ signedHeight fv gv=signedHeight fu gu-2 := by
  unfold moveSign at bad
  unfold signedHeight
  by_cases H : fu<gu
  · have J : gv<fv := by simp [H] at bad; omega
    simp only [if_pos H,if_neg (by omega : ¬ fv<gv)]
    omega
  · have J : fv<gv := by simp [H] at bad; omega
    simp only [if_neg H,if_pos J]
    omega

theorem exists_least (xs : List V) (P : V→Prop) (score : V→Int)
    (hex : ∃ x,x∈xs ∧ P x) :
    ∃ u,u∈xs ∧ P u ∧ ∀ v,v∈xs → P v → score u≤score v := by
  classical
  induction xs with
  | nil => simp at hex
  | cons z xs ih =>
    by_cases H : ∃ x,x∈xs ∧ P x
    · obtain ⟨u,hu,hP,hscore⟩ := ih H
      by_cases Hz : P z
      · by_cases Hq : score z≤score u
        · refine ⟨z,by simp,Hz,?_⟩
          intro v hv hp
          rcases List.mem_cons.1 hv with rfl|hv
          · exact Int.le_refl _
          · exact Int.le_trans Hq (hscore v hv hp)
        · refine ⟨u,by simp [hu],hP,?_⟩
          intro v hv hp
          rcases List.mem_cons.1 hv with rfl|hv
          · omega
          · exact hscore v hv hp
      · refine ⟨u,by simp [hu],hP,?_⟩
        intro v hv hp
        rcases List.mem_cons.1 hv with rfl|hv
        · contradiction
        · exact hscore v hv hp
    · have Hz : P z := by
        obtain ⟨x,hx,hpx⟩ := hex
        rcases List.mem_cons.1 hx with rfl|hx
        · exact hpx
        · exact (H ⟨x,hx,hpx⟩).elim
      refine ⟨z,by simp,Hz,?_⟩
      intro v hv hp
      rcases List.mem_cons.1 hv with rfl|hv
      · exact Int.le_refl _
      · exact (H ⟨v,hv,hp⟩).elim

/-- A finite simple network satisfying the common residue and signed-sum
constraints always admits a legal move toward a distinct target. -/
theorem legal_move {V : Type} (xs : List V) (cover : ∀ x,x∈xs)
    (E : V→V→Prop) (Eloop : ∀ x,¬ E x x) (f g : V→Int) (P : V→Prop)
    (Pin : ∀ x,P x → f x=g x) (Cong : ∀ x,f x%4=g x%4)
    (F : Feasible E f) (G : Feasible E g) (D : ∃ x,f x≠g x) :
    ∃ x, f x≠g x ∧ ¬ P x ∧ Feasible E (update f g x) ∧
      (∀ y,P y → update f g x y=f y) ∧
      (∀ y,update f g x y%4=g y%4) := by
  classical
  obtain ⟨u,_,hu,Min⟩ := exists_least xs (fun x => f x≠g x)
    (fun x => signedHeight (f x) (g x)) (by
      obtain ⟨x,hx⟩ := D
      exact ⟨x,cover _,hx⟩)
  have NotPin : ¬ P u := fun h => hu (Pin u h)
  refine ⟨u,hu,NotPin,?_,?_,?_⟩
  · intro x y H
    by_cases hx : x=u
    · subst x
      have Hy : y≠u := by intro J; subst y; exact Eloop _ H
      simp only [update,if_pos rfl,if_neg Hy]
      by_cases B : f u+4*moveSign (f u) (g u)+f y= -2 ∨
                   f u+4*moveSign (f u) (g u)+f y=2
      · exact B
      · obtain ⟨Y,S⟩ := blocker _ _ _ _ hu (Cong u) (F u y H) (G u y H) B
        have K := Min y (cover y) Y
        change signedHeight (f u) (g u)≤signedHeight (f y) (g y) at K
        omega
    · by_cases hy : y=u
      · subst y
        simp only [update,if_pos rfl,if_neg hx]
        have Fx : f u+f x= -2 ∨ f u+f x=2 := by
          simpa [Int.add_comm] using F x u H
        have Gx : g u+g x= -2 ∨ g u+g x=2 := by
          simpa [Int.add_comm] using G x u H
        by_cases B : f u+4*moveSign (f u) (g u)+f x= -2 ∨
                     f u+4*moveSign (f u) (g u)+f x=2
        · simpa [Int.add_comm] using B
        · obtain ⟨X,S⟩ := blocker _ _ _ _ hu (Cong u) Fx Gx B
          have K := Min x (cover x) X
          change signedHeight (f u) (g u)≤signedHeight (f x) (g x) at K
          omega
      · simpa only [update,if_neg hx,if_neg hy] using F x y H
  · intro y py
    have N : y≠u := fun Y => NotPin (Y ▸ py)
    simp only [update,if_neg N]
  · intro y
    have C := Cong y
    unfold update
    split <;> omega

#print axioms blocker
#print axioms legal_move


def mass (xs : List V) (f g : V→Int) : Nat :=
  match xs with
  | [] => 0
  | x::rest => (f x-g x).natAbs + mass rest f g

theorem mass_congr (xs : List V) (f h g : V→Int)
    (eq : ∀ x,x∈xs → f x=h x) : mass xs f g=mass xs h g := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    have ez := eq z (by simp)
    have R := ih (by intro x hx; exact eq x (by simp [hx]))
    simp only [mass,ez,R]

theorem mass_self (xs : List V) (f : V→Int) : mass xs f f=0 := by
  induction xs with
  | nil => rfl
  | cons z zs ih => simp [mass,ih]

theorem point_mass_drop (x y : Int) (hne : x≠y) (hmod : x%4=y%4) :
    (x-y).natAbs = (x+4*moveSign x y-y).natAbs+4 := by
  unfold moveSign
  by_cases H : x<y
  · rw [if_pos H]
    have Ha : -(x-y)=y-x := by omega
    have Hb : -(x+4*1-y)=y-x-4 := by omega
    have A : ↑(x-y).natAbs=y-x := by
      rw [← Int.natAbs_neg (x-y),Ha,Int.natAbs_of_nonneg (by omega)]
    have B : ↑(x+4*1-y).natAbs=y-x-4 := by
      rw [← Int.natAbs_neg (x+4*1-y),Hb,Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg H]
    have A := Int.natAbs_of_nonneg (show 0≤x-y by omega)
    have B := Int.natAbs_of_nonneg (show 0≤x+4*(-1)-y by omega)
    omega

theorem mass_drop (xs : List V) (f g : V→Int) (u : V) (hx : u∈xs)
    (nodup : xs.Nodup) (hne : f u≠g u) (hmod : f u%4=g u%4) :
    mass xs f g=mass xs (update f g u) g+4 := by
  classical
  induction xs with
  | nil => simp at hx
  | cons x rest ih =>
    obtain ⟨Notin,N⟩ := List.nodup_cons.1 nodup
    rcases List.mem_cons.1 hx with rfl|hR
    · have M := mass_congr rest f (update f g u) g (by
        intro v hv
        have D : v≠u := by intro J; subst v; exact Notin hv
        simp [update,D])
      have D := point_mass_drop (f u) (g u) hne hmod
      simp only [mass,update,if_pos rfl]
      change mass rest f g=mass rest (update f g u) g at M
      have U : update f g u u = f u+4*moveSign (f u) (g u) := by simp [update]
      -- Unfolding only the first point leaves the recursive sums unchanged.
      change (f u-g u).natAbs+mass rest f g =
        (f u+4*moveSign (f u) (g u)-g u).natAbs+mass rest (update f g u) g+4
      omega
    · have ne : x≠u := by intro J; subst x; exact Notin hR
      have M := ih hR N
      change (f x-g x).natAbs+mass rest f g =
        (update f g u x-g x).natAbs+mass rest (update f g u) g+4
      rw [show update f g u x=f x by simp [update,ne],M]
      omega

def Step (f h : V→Int) : Prop :=
  ∃ u, (h u=f u+4 ∨ h u=f u-4) ∧ ∀ v,v≠u → h v=f v

inductive Walk (E : V→V→Prop) (P : V→Prop) : Nat → (V→Int) → (V→Int) → Prop
  | nil {f} : Walk E P 0 f f
  | cons {k f h g} : Step f h → Feasible E h → (∀ x,P x→h x=f x) → Walk E P k h g → Walk E P (k+1) f g

theorem step_update {V : Type} (f g : V→Int) (u : V) : Step f (update f g u) := by
  classical
  refine ⟨u,?_,?_⟩
  · by_cases H : f u<g u
    · exact Or.inl (by simp [update,moveSign,H])
    · right; simp [update,moveSign,H]; omega
  · intro v h
    simp [update,h]

/-- Greedy connectedness, with exact move count, for the abstract finite
prefix network. -/
theorem optimal_walk_exists {V : Type} (xs : List V) (cover : ∀ x,x∈xs)
    (N : xs.Nodup) (E : V→V→Prop) (Eloop : ∀ x,¬ E x x)
    (g : V→Int) (G : Feasible E g) (P : V→Prop) :
    ∀ f : V→Int, (∀ x,P x → f x=g x) → (∀ x,f x%4=g x%4) →
      Feasible E f → ∃ k, Walk E P k f g ∧ mass xs f g=4*k := by
  classical
  intro f
  induction Hm : mass xs f g using Nat.strongRecOn generalizing f with
  | ind t IH =>
    intro Pin Cong F
    by_cases Eq : f=g
    · subst f
      exact ⟨0,Walk.nil,by simpa [mass_self] using Hm.symm⟩
    · have D : ∃ x,f x≠g x := by
        by_cases C : ∃ x,f x≠g x
        · exact C
        · exfalso
          apply Eq
          funext x
          by_cases R : f x=g x
          · exact R
          · exact (C ⟨x,R⟩).elim
      obtain ⟨u,hu,_,H,Ret,Mod⟩ := legal_move xs cover E Eloop f g P Pin Cong F G D
      have M := mass_drop xs f g u (cover _) N hu (Cong u)
      obtain ⟨k,W,K⟩ := IH (mass xs (update f g u) g) (by omega)
        (update f g u) rfl (fun x hx => (Ret x hx).trans (Pin x hx)) Mod H
      exact ⟨k+1,Walk.cons (step_update f g u) H Ret W,by omega⟩

#print axioms optimal_walk_exists


theorem point_step_upper (f h g : Int) (H : h=f+4 ∨ h=f-4) :
    (f-g).natAbs ≤ (h-g).natAbs+4 := by
  have N : (f-h).natAbs=4 := by
    rcases H with H|H
    · rw [show f-h= -4 by omega]; decide
    · rw [show f-h=4 by omega]; decide
  have Q := Int.natAbs_add_le (f-h) (h-g)
  rw [show f-h+(h-g)=f-g by omega,N] at Q
  omega

theorem mass_step_upper (xs : List V) (N : xs.Nodup) (f h g : V→Int)
    (S : Step f h) : mass xs f g≤mass xs h g+4 := by
  classical
  obtain ⟨u,U,R⟩ := S
  induction xs with
  | nil => simp [mass]
  | cons v xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.1 N
    by_cases H : v=u
    · subst v
      have B : mass xs f g=mass xs h g := mass_congr xs f h g (by
        intro w hw
        apply Eq.symm
        exact R w (by intro Z; subst w; exact hx hw))
      have J := point_step_upper (f u) (h u) (g u) U
      change (f u-g u).natAbs+mass xs f g≤(h u-g u).natAbs+mass xs h g+4
      omega
    · have B := ih hn
      change (f v-g v).natAbs+mass xs f g≤(h v-g v).natAbs+mass xs h g+4
      rw [R v H]
      omega

theorem walk_lower_bound (xs : List V) (N : xs.Nodup) {E : V→V→Prop}
    {P : V→Prop} {k : Nat} {f g : V→Int} (W : Walk E P k f g) :
    mass xs f g≤4*k := by
  induction W with
  | nil => simp [mass_self]
  | @cons k f h g S H Pin W ih =>
    have M := mass_step_upper xs N f h g S
    omega

/-- Exact distance: existence of a walk of |F-G|_1/4 moves and
the matching lower bound for any feasible pinned walk. -/
theorem exact_distance {V : Type} (xs : List V) (cover : ∀ x,x∈xs)
    (N : xs.Nodup) (E : V→V→Prop) (Eloop : ∀ x,¬ E x x)
    (f g : V→Int) (P : V→Prop)
    (Pin : ∀ x,P x→f x=g x) (Cong : ∀ x,f x%4=g x%4)
    (F : Feasible E f) (G : Feasible E g) :
    ∃ k, Walk E P k f g ∧ mass xs f g=4*k ∧ ∀ l,Walk E P l f g→k≤l := by
  obtain ⟨k,W,K⟩ := optimal_walk_exists xs cover N E Eloop g G P f Pin Cong F
  refine ⟨k,W,K,?_⟩
  intro l H
  have Q := walk_lower_bound xs N H
  omega

#print axioms exact_distance

end ToeplitzSwitch
