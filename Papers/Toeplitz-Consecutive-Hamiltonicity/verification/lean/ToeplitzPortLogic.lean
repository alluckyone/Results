import ToeplitzAudit

namespace Toeplitz
open ToeplitzAudit

def InBand (L U d : Int) := L≤d ∧ d≤U

def turn (c s : Int) (inward : Bool) (d : Int) :=
  if inward then c-d else c-2*s-d

def phaseIndex (b : Bool) : Int := if b then 1 else 0

theorem turn_odd (c s d : Int) (b : Bool) (hc : c%2=1) :
    (turn c s b d+phaseIndex (!b))%2 = (d+phaseIndex b)%2 := by
  cases b <;> simp only [turn,phaseIndex,Bool.not_true,Bool.not_false,↓reduceIte,
    Bool.false_eq_true] <;> omega

theorem turn_orbit (c s d : Int) (b : Bool) :
    Orbit c (2*s) d (turn c s b d) := by
  cases b
  · exact B_preserves_orbit c s d
  · exact A_preserves_orbit c s d

theorem turn_twice (c s d : Int) (b : Bool) :
    turn c s (!b) (turn c s b d) = d+(if b then -(2*s) else 2*s) := by
  cases b <;> simp only [turn,Bool.not_true,Bool.not_false,↓reduceIte,
    Bool.false_eq_true] <;> omega

def distanceToEnd (L U d : Int) (b : Bool) : Nat :=
  (if b then d-L else U-d).toNat

theorem distance_decay (L U c s d : Int) (b : Bool) (hs : 0<s)
    (inD : InBand L U d) (inE : InBand L U (turn c s (!b) (turn c s b d))) :
    distanceToEnd L U (turn c s (!b) (turn c s b d)) b < distanceToEnd L U d b := by
  rw [turn_twice] at inE ⊢
  cases b <;> simp only [distanceToEnd,InBand,↓reduceIte,Bool.false_eq_true] at * <;> omega

theorem walk_to_terminal (L U c s : Int) (hs : 0<s) (hc : c%2=1)
    (C : Int → Int → Prop) (rid : ∀ d, C d d)
    (trs : ∀ d e f, C d e → C e f → C d f)
    (step : ∀ d b, InBand L U d → InBand L U (turn c s b d) → C d (turn c s b d))
    (d : Int) (b : Bool) (hd : InBand L U d) :
    ∃ e b', InBand L U e ∧ ¬ InBand L U (turn c s b' e) ∧ C d e ∧
      Orbit c (2*s) d e ∧ (e+phaseIndex b')%2=(d+phaseIndex b)%2 := by
  suffices H : ∀ n : Nat, ∀ d b, distanceToEnd L U d b=n → InBand L U d →
    ∃ e b', InBand L U e ∧ ¬ InBand L U (turn c s b' e) ∧ C d e ∧
      Orbit c (2*s) d e ∧ (e+phaseIndex b')%2=(d+phaseIndex b)%2 from
    H _ d b rfl hd
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d b hN hD
    by_cases hb : InBand L U (turn c s b d)
    · let t := turn c s b d
      by_cases ht : InBand L U (turn c s (!b) t)
      · let u := turn c s (!b) t
        have hn := distance_decay L U c s d b hs hD ht
        rw [hN] at hn
        obtain ⟨e,b',he,term,ce,oe,pe⟩ := ih _ hn u b rfl ht
        have cu := trs d t u (step d b hD hb) (step t (!b) hb ht)
        have os := orbit_trans c (2*s) d t u (turn_orbit c s d b) (turn_orbit c s t (!b))
        have ps := turn_odd c s t (!b) hc
        rw [Bool.not_not] at ps
        exact ⟨e,b',he,term,trs d u e cu ce,orbit_trans c (2*s) d u e os oe,
          pe.trans (ps.trans (turn_odd c s d b hc))⟩
      · exact ⟨t,!b,hb,ht,step d b hD hb,turn_orbit c s d b,turn_odd c s d b hc⟩
    · exact ⟨d,b,hD,hb,rid d,Or.inl rfl,rfl⟩

theorem terminalIndex_range (L U s i : Int) (_hs : 0<s) (size : L+s-1≤U)
    (hi : 0≤i ∧ i<2*s) :
    InBand L U (terminalIndex L U s i) := by
  unfold terminalIndex InBand
  split <;> omega

def portIsInput (s i : Int) : Bool := decide (s≤i)

theorem terminal_turn_missing (L U c s i : Int) (_hs : 0<s) (hsum : L+U=c-s)
    (hi : 0≤i ∧ i<2*s) :
    ¬ InBand L U (turn c s (portIsInput s i) (terminalIndex L U s i)) := by
  unfold portIsInput terminalIndex turn InBand
  split <;> simp_all <;> omega

theorem terminal_describe (L U c s d : Int) (b : Bool) (spos : 0<s)
    (sum : L+U=c-s) (h : InBand L U d) (term : ¬ InBand L U (turn c s b d)) :
    ∃ i, (0≤i ∧ i<2*s) ∧ terminalIndex L U s i=d ∧ portIsInput s i=b := by
  cases b
  · refine ⟨U-d,?_,?_,?_⟩
    · simp only [InBand,turn,↓reduceIte,Bool.false_eq_true] at *
      omega
    · unfold terminalIndex
      rw [if_pos (by simp only [turn,InBand,Bool.false_eq_true,↓reduceIte] at *; omega)]
      omega
    · unfold portIsInput
      apply decide_eq_false
      simp only [turn,InBand,Bool.false_eq_true,↓reduceIte] at *
      omega
  · refine ⟨s+d-L,?_,?_,?_⟩
    · simp only [InBand,turn,↓reduceIte] at *
      omega
    · unfold terminalIndex
      rw [if_neg (by simp only [InBand] at h; omega)]
      omega
    · unfold portIsInput
      apply decide_eq_true
      simp only [InBand] at h
      omega

theorem ports_reflection (L U c s : Int) (hs : 0<s) (hc : c%2=1) (hsum : L+U=c-s)
    (size : L+s-1≤U) (C : Int → Int → Prop) (rid : ∀ d, C d d)
    (trs : ∀ d e f, C d e → C e f → C d f)
    (step : ∀ d b, InBand L U d → InBand L U (turn c s b d) → C d (turn c s b d))
    (i : Int) (hi : 0≤i ∧ i<2*s) :
    C (terminalIndex L U s i) (terminalIndex L U s (refl (2*U-c) (2*s) i)) := by
  let d := terminalIndex L U s i
  let b := portIsInput s i
  have hd : InBand L U d := terminalIndex_range L U s i hs size hi
  obtain ⟨e,b',he,term,H,O,P⟩ :=
    walk_to_terminal L U c s hs hc C rid trs step d (!b) hd
  obtain ⟨j,hj,E,B⟩ := terminal_describe L U c s e b' hs hsum he term
  have ij : i≠j := by
    intro q
    subst j
    have D : d=e := E
    have J : b=b' := B
    rw [← D,← J] at P
    generalize b = bb at P
    cases bb <;> simp only [phaseIndex,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte] at P <;> omega
  rw [← E] at H O
  have Eq := terminal_pairing L U c s i j hsum hi hj ij O
  change j = refl (2*U-c) (2*s) i at Eq
  exact Eq ▸ H

#print axioms ports_reflection

end Toeplitz
