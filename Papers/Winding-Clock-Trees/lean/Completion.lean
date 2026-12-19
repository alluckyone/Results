import Walk

namespace Exchange

abbrev Bits (ι : Type) := ι → Bool
abbrev Readout (ι : Type) := ι → Option Bool

def FiniteSites (ι : Type) := ∃ sites : List ι, ∀ i, i ∈ sites

theorem finite_sites (n : Nat) : FiniteSites (Fin n) :=
  ⟨List.ofFn id,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

variable {ι F : Type} {x y : Bits ι} {p q : Readout ι} {Q : Bits ι → Prop}

def Extends (p : Readout ι) (x : Bits ι) := ∀ i b, p i = some b → x i = b

def Conflict (p q : Readout ι) (i : ι) :=
  ∃ a b, p i = some a ∧ q i = some b ∧ a ≠ b

def Compatible (p q : Readout ι) :=
  ∀ i j, Conflict p q i → Conflict p q j → i = j

def Mix (x y z : Bits ι) := ∀ i, z i = x i ∨ z i = y i

/-- The subcube spanned by two assignments is connected. Repetitions
in the list of available coordinates are harmless. -/
theorem cube (fin : FiniteSites ι) (good : ∀ z, Mix x y z → Q z) : Reach Q One x y := by
  classical
  obtain ⟨sites,all⟩ := fin
  have agree : ∀ i, i ∉ sites → x i = y i := fun i h => False.elim (h (all i))
  clear all
  induction sites generalizing x with
  | nil =>
    have eq := funext fun i => agree i (by simp)
    rw [← eq]
    exact ⟨0,.nil (good _ (fun _ => .inl rfl))⟩
  | cons i is ih =>
    let z (j : ι) := if j = i then y j else x j
    have a (j : ι) (h : j ∉ is) : z j = y j := by
      unfold z
      split
      · rfl
      · exact agree _ (by simp_all)
    have m : Mix x y z := by intro j; unfold z; split <;> simp
    have tail : Reach Q One z y := by
      apply ih _ a
      intro w h
      apply good
      intro j
      rcases h j with e | e
      · rw [e]; exact m j
      · exact .inr e
    rcases One.or_eq (f := x) (g := z) i (by intro j h; simp [z,h]) with eq|step
    · rw [eq]; exact tail
    · exact Reach.trans ⟨1,.single (good _ (fun _ => .inl rfl)) step (good _ m)⟩ tail

theorem completions (fin : FiniteSites ι) (hx : Extends p x) (hy : Extends p y)
    (good : ∀ z, Extends p z → Q z) : Reach Q One x y := by
  apply cube fin
  intro z m
  apply good
  intro i b e
  rcases m i with a|a
  · exact a.trans (hx _ _ e)
  · exact a.trans (hy _ _ e)

def fill (p q : Readout ι) : Bits ι := fun i => (p i).getD ((q i).getD false)

private theorem fills (p q : Readout ι) : Extends p (fill p q) := by
  intro i b e
  simp [fill,e]

private theorem conflict (i : ι) (h : fill p q i ≠ fill q p i) : Conflict p q i := by
  cases a : p i <;> cases b : q i <;> simp_all [Conflict,fill]

theorem bridge (h : Compatible p q) :
    ∃ x y, Extends p x ∧ Extends q y ∧ (x = y ∨ One x y) := by
  refine ⟨_,_,fills p q,fills q p,?_⟩
  by_cases e : ∃ i, fill p q i ≠ fill q p i
  · obtain ⟨i,d⟩ := e
    right
    exact ⟨i,d,fun j n => Classical.byContradiction fun a =>
      n (h _ _ (conflict j a) (conflict i d))⟩
  · left
    exact funext fun i => Classical.byContradiction fun a => e ⟨i,a⟩

/-- Turn each physical step into a walk within a completion cube
followed by at most one crossing step. The final cube must also be
traversable when the original walk has length zero. -/
theorem transport (fin : FiniteSites ι) {P : F → Prop} {R : F → F → Prop}
    {f g : F} {n : Nat} (read : F → Readout ι)
    (valid : ∀ a, P a → ∀ z, Extends (read a) z → Q z)
    (edge : ∀ a b, R a b → Compatible (read a) (read b))
    (w : Walk P R f g n) (hx : Extends (read f) x) (hy : Extends (read g) y) :
    Reach Q One x y := by
  induction w generalizing x with
  | nil h => exact completions fin hx hy (valid _ h)
  | cons h r t ih =>
    obtain ⟨a,b,u,v,e⟩ := bridge (edge _ _ r)
    refine (completions fin hx u (valid _ h)).trans ?_
    rcases e with eq|step
    · rw [eq]; exact ih v hy
    · exact Reach.trans ⟨1,.single (valid _ h _ u) step (valid _ t.start _ v)⟩ (ih v hy)

#print axioms cube
#print axioms bridge
#print axioms transport

end Exchange
