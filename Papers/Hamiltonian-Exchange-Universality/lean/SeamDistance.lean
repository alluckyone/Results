import SeamChain

namespace Exchange.Seam

namespace Box

theorem zero (b : Box) (x y : b.V) : b.dist x y = 0 ↔ x = y := by
  induction b with
  | point => cases x; cases y; exact ⟨fun _ => rfl,fun _ => rfl⟩
  | four => simp [dist]
  | prod a b l r =>
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    rw [dist,Nat.add_eq_zero_iff,l,r,Prod.mk.injEq]

theorem unit (b : Box) {x y : b.V} (m : b.edge x y) (z : b.V) :
    b.dist x z ≤ b.dist y z + 1 := by
  induction b with
  | point => exact (show False from m).elim
  | four => simp only [dist]; split <;> omega
  | prod a b l r =>
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    obtain ⟨z,k⟩ := z
    simp only [edge,Cart] at m
    simp only [dist]
    rcases m with ⟨e,rfl⟩|⟨rfl,e⟩
    · have := l e z; omega
    · have := r e k; omega

theorem greedy (b : Box) (x y : b.V) (d : x ≠ y) :
    ∃ z, b.edge x z ∧ b.dist x y = b.dist z y + 1 := by
  induction b with
  | point => cases x; cases y; contradiction
  | four => exact ⟨y,d,by simp [dist,d]⟩
  | prod a b l r =>
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    by_cases p : x = y
    · subst y
      obtain ⟨k,h,e⟩ := r i j (fun u => d (by rw [u]))
      exact ⟨(x,k),.inr ⟨rfl,h⟩,by simp only [dist]; omega⟩
    · obtain ⟨z,h,e⟩ := l x y p
      exact ⟨(z,i),.inl ⟨h,rfl⟩,by simp only [dist]; omega⟩

theorem diameter (b : Box) : (∀ x y, b.dist x y ≤ b.width) ∧ b.dist b.low b.high = b.width := by
  induction b with
  | point => exact ⟨fun _ _ => Nat.le_refl _,rfl⟩
  | four => exact ⟨fun x y => by rw [dist,width]; split <;> decide,rfl⟩
  | prod a b l r =>
    constructor
    · rintro ⟨x,i⟩ ⟨y,j⟩
      exact Nat.add_le_add (l.1 x y) (r.1 i j)
    · rw [low,high,dist,width,l.2,r.2]
end Box

theorem core_diameter (h) : (∀ x y, cost h x y + 3*h + 10 ≤ 15*2^h) ∧
    cost h (initial h) (last h) + 3*h + 10 = 15*2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have t := span h
    constructor
    · rintro ⟨x,s⟩ ⟨y,u⟩
      have a := ih.1 x y
      have b := t.1 x
      have c := t.1 y
      simp only [cost,track,gap,Nat.pow_succ]; omega
    · simp only [initial,last,cost,track,gap,Nat.pow_succ,(extremes h).1,Fin.val_zero]
      omega

theorem rank_gap (h) (x y : State h) : gap (rank h x) (rank h y) ≤ cost h x y := by
  generalize e : cost h x y = k
  induction k generalizing x with
  | zero => rw [(same _ _ _).mp e]; simp [gap]
  | succ k ih =>
    obtain ⟨z,m,d,_⟩ := greedy h x y (fun u => by have := (same _ _ _).mpr u; omega)
    have p := ih z (by omega)
    have q := speed h m
    unfold gap at *
    omega

/-- On a change of output the distance to *every* fixed destination
changes by exactly the same signed unit as the remaining output gap. -/
theorem signed (h) {x y : State h} (m : motion h x y) (d : rank h x ≠ rank h y) (z : State h) :
    cost h x z + gap (rank h y) (rank h z) = cost h y z + gap (rank h x) (rank h z) := by
  cases h with
  | zero =>
    simp only [motion,Near,rank,half] at m d
    simp only [cost,gap,rank,half]; omega
  | succ h =>
    obtain ⟨x,s⟩ := x
    obtain ⟨y,t⟩ := y
    obtain ⟨z,u⟩ := z
    simp only [motion,Near,track,rank,rise,half] at m d
    rcases m with ⟨rfl,e⟩|⟨p,e⟩
    · simp only [cost,track,rank,rise,half,gap]; omega
    · have := speed h p
      unfold gap at this
      by_cases eq : rank h x = rank h y <;> omega

variable {h : Nat} {b : Box}

def distance (x y : Place h b) := cost h x.1 y.1 + b.dist x.2 y.2

def corner (n) (c : Box) : Place n c := (last n,c.high)

theorem marked (n c) : level (start n c) = 0 ∧ level (goal n c) = 3*2^n ∧
    distance (start n c) (goal n c) + 4 = 9*2^n := by
  simp only [start,goal,level,distance,Box.zero _ _ _ |>.mpr rfl,Nat.add_zero]
  exact extremes n

theorem diameter (w : b.width = 9+12*h) :
    (∀ x y : Place h b, distance x y + 1 ≤ 15*2^h + 9*h) ∧
      distance (start h b) (corner h b) + 1 = 15*2^h + 9*h := by
  constructor
  · intro x y
    have l := (core_diameter h).1 x.1 y.1
    have r := b.diameter.1 x.2 y.2
    unfold distance; omega
  · have := (core_diameter h).2
    simp only [start,corner,distance,b.diameter.2]; omega

theorem dist_zero (x y : Place h b) : distance x y = 0 ↔ x = y := by
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := y
  simp only [distance,Nat.add_eq_zero_iff,same,Box.zero,Prod.mk.injEq]

theorem gap_le (x y : Place h b) : gap (level x) (level y) ≤ distance x y :=
  Nat.le_trans (rank_gap h x.1 y.1) (Nat.le_add_right _ _)

theorem rate {x y : Place h b} (m : step h b x y) : gap (level x) (level y) ≤ 1 := by
  rcases m with ⟨e,_⟩|⟨p,_⟩
  · exact speed _ e
  · simp [level,p,gap]

theorem unit_step {x y : Place h b} (m : step h b x y) (z : Place h b) :
    distance x z ≤ distance y z + 1 := by
  unfold distance
  rcases m with ⟨e,p⟩|⟨p,e⟩
  · have := unit _ e z.1
    rw [p]; omega
  · have := b.unit e z.2
    rw [p]; omega

theorem signed_step {x y : Place h b} (m : step h b x y) (d : level x ≠ level y) (z : Place h b) :
    distance x z + gap (level y) (level z) = distance y z + gap (level x) (level z) := by
  rcases m with ⟨e,p⟩|⟨p,_⟩
  · have := signed h e d z.1
    unfold distance level
    rw [p]; omega
  · exact (d (congrArg (rank h) p)).elim

theorem advance (x y : Place h b) (d : x ≠ y) : ∃ z, step h b x z ∧
    distance x y = distance z y + 1 ∧ between (level x) (level z) (level y) := by
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := y
  by_cases p : x = y
  · subst y
    obtain ⟨k,e,v⟩ := b.greedy i j fun g => d (by rw [g])
    exact ⟨(x,k),.inr ⟨rfl,e⟩,by simp only [distance]; omega,.inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  · obtain ⟨z,e,v,t⟩ := greedy h x y p
    exact ⟨(z,i),.inl ⟨e,rfl⟩,by simp only [distance]; omega,t⟩

#print axioms core_diameter
#print axioms marked
#print axioms diameter
#print axioms signed_step
#print axioms advance
end Exchange.Seam
