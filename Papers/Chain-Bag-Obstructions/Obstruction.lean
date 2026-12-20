import Std

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024

namespace ChainBags

-- Column zero is the low bit. Both sides of the counterexample use these rows.
def rows := [23, 43, 5, 9, 18, 34]

abbrev incident (i j : Fin 6) := (rows[i.val]'i.isLt).testBit j.val = true

def next (k i : Nat) := if i + 1 = k then 0 else i + 1

/-- Column j touches just rows j and j+1 in cyclic order on the chosen vertices. -/
def Hole (k : Nat) (r c : Nat → Fin 6) : Prop :=
  (∀ i j, i < j → j < k → r i ≠ r j ∧ c i ≠ c j) ∧
  ∀ i j, i < k → j < k → (incident (r i) (c j) ↔ i = j ∨ i = next k j)

private theorem middle :
    ∀ x i j a b : Fin 6, incident x i → incident x j →
      incident a i → ¬incident a j → incident b j → ¬incident b i → x.val < 2 := by
  decide +kernel

private theorem early {k : Nat} {r c : Nat → Fin 6} (hk : 3 ≤ k)
    (h : Hole k r c) (i : Nat) (hi : i < k) : (r i).val < 2 := by
  let p := if i = 0 then k - 1 else i - 1
  let q := next k i
  have indices : p < k ∧ q < k ∧ next k p = i ∧ p ≠ i ∧ p ≠ q ∧ q ≠ i := by
    unfold p q next
    split <;> split <;> split <;> omega
  obtain ⟨hp, hq, he, hpi, hpq, hqi⟩ := indices
  apply middle (r i) (c p) (c i) (r p) (r q)
  · exact (h.2 i p hi hp).mpr (.inr he.symm)
  · exact (h.2 i i hi hi).mpr (.inl rfl)
  · exact (h.2 p p hp hp).mpr (.inl rfl)
  · exact fun e => ((h.2 p i hp hi).mp e).elim hpi hpq
  · exact (h.2 q i hq hi).mpr (.inr rfl)
  · exact fun e => ((h.2 q p hq hp).mp e).elim (Ne.symm hpq) (fun t => hqi (t.trans he))

theorem chordalBipartite (k : Nat) (hk : 3 ≤ k) (r c : Nat → Fin 6) : ¬Hole k r c := by
  intro h
  have h0 := early hk h 0 (by omega)
  have h1 := early hk h 1 (by omega)
  have h2 := early hk h 2 (by omega)
  have h01 := (h.1 0 1 (by decide) (by omega)).1
  have h02 := (h.1 0 2 (by decide) (by omega)).1
  have h12 := (h.1 1 2 (by decide) (by omega)).1
  omega

def intersections : List Nat → List Nat
  | [] => [63]
  | r :: rs =>
    let rest := intersections rs
    rest ++ rest.map (r &&& ·)

def intents := (intersections rows).eraseDups

theorem panel : intents = [63, 34, 18, 2, 9, 0, 5, 1, 43, 23, 3] := by
  decide +kernel

abbrev below (a b : Nat) := a &&& b = a
abbrev comparable (a b : Nat) := below a b ∨ below b a

abbrev cover (a b : Nat) :=
  a ∈ intents ∧ b ∈ intents ∧ a ≠ b ∧ below a b ∧
  ∀ z ∈ intents, below a z → below z b → z = a ∨ z = b

/-- Every chordal simple graph satisfies this one necessary condition. -/
def NoSquare (E : Nat → Nat → Prop) :=
  ∀ a b c d, a ≠ c → b ≠ d → E a b → E b c → E c d → E d a → E a c ∨ E b d

theorem obstruction (E : Nat → Nat → Prop)
    (has : ∀ a b, cover a b → E a b ∧ E b a)
    (only : ∀ a b, E a b → a ≠ b ∧ comparable a b) : ¬NoSquare E := by
  intro rule
  have force (a b d : Nat) (h : a ≠ b ∧ ¬comparable 3 d ∧
      cover a 3 ∧ cover 3 b ∧ cover a d ∧ cover d b) : E a b ∧ E b a := by
    obtain ⟨hab, hd, h₁, h₂, h₃, h₄⟩ := h
    have hne : 3 ≠ d := by
      intro he
      subst d
      exact hd (by decide)
    have ban : ¬E 3 d := fun e => hd (only _ _ e).2
    exact ⟨(rule a 3 b d hab hne (has _ _ h₁).1 (has _ _ h₂).1
        (has _ _ h₄).2 (has _ _ h₃).2).resolve_right ban,
      (rule b 3 a d hab.symm hne (has _ _ h₂).2 (has _ _ h₁).2
        (has _ _ h₃).1 (has _ _ h₄).1).resolve_right ban⟩
  have a := force 1 23 5 (by decide)
  have b := force 2 23 18 (by decide)
  have c := force 2 43 34 (by decide)
  have d := force 1 43 9 (by decide)
  rcases rule 1 23 2 43 (by decide) (by decide) a.1 b.2 c.1 d.2 with e | e
  · exact (by decide : ¬comparable 1 2) (only _ _ e).2
  · exact (by decide : ¬comparable 23 43) (only _ _ e).2

#print axioms chordalBipartite
#print axioms panel
#print axioms obstruction

end ChainBags
