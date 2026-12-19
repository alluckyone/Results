import Walk

namespace Exchange.Seam

abbrev Label := Fin 3
abbrev Phase := Fin 4
abbrev Ring := Label × Phase

def gap (a b : Nat) := a-b + (b-a)
def between (a b c : Nat) := a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a
def colour (r : Nat) : Label := ⟨r%3,by omega⟩
def half (s : Nat) := (s+1)/2
def rise (r : Nat) (s : Phase) := 2*r + half s.val
def track (r : Nat) (s : Phase) := 3*r + s.val

/-- A turn goes round the ring by changing output, private trit,
output, input, three times in succession. -/
def output (a : Ring) := colour (rise a.1.val a.2)
def tick (a b : Ring) :=
  (a.1 = b.1 ∧ Near a.2.val b.2.val) ∨
  (a.2 = 3 ∧ b.2 = 0 ∧ colour (a.1.val+1) = b.1) ∨
  (b.2 = 3 ∧ a.2 = 0 ∧ colour (b.1.val+1) = a.1)

@[reducible] def State : Nat → Type
  | 0 => Fin 6
  | h+1 => State h × Phase

def rank : (h : Nat) → State h → Nat
  | 0, x => half x.val
  | h+1, (x,s) => rise (rank h x) s

def cost : (h : Nat) → State h → State h → Nat
  | 0, x,y => gap x.val y.val
  | h+1, (x,s), (y,t) => cost h x y + gap (track (rank h x) s) (track (rank h y) t)

def motion : (h : Nat) → State h → State h → Prop
  | 0, x,y => Near x.val y.val
  | h+1, (x,s), (y,t) =>
      (x = y ∧ Near s.val t.val) ∨
      (motion h x y ∧ track (rank h x) s = track (rank h y) t)

def initial : (h : Nat) → State h
  | 0 => 0
  | n+1 => (initial n,0)

def target : (h : Nat) → State h
  | 0 => 5
  | n+1 => (target n,0)

def last : (h : Nat) → State h
  | 0 => 5
  | n+1 => (last n,3)

theorem mod_step {r s : Nat} (d : gap r s ≤ 1) : colour r = colour s ↔ r = s := by
  simp only [Fin.ext_iff,colour]
  unfold gap at d
  omega

theorem output_rank (r : Nat) (s : Phase) : output (colour r,s) = colour (rise r s) := by
  simp only [output,rise,colour,Fin.ext_iff]
  omega

theorem ticks {r t : Nat} (d : gap r t ≤ 1) (s u : Phase) :
    tick (colour r,s) (colour t,u) ↔
      (r = t ∧ Near s.val u.val) ∨ (r ≠ t ∧ track r s = track t u) := by
  simp only [tick,Near,colour,Fin.ext_iff,track]
  unfold gap at d
  omega

theorem speed (h) {x y : State h} (e : motion h x y) : gap (rank h x) (rank h y) ≤ 1 := by
  induction h with
  | zero =>
    simp only [motion,Near] at e
    simp only [rank,half,gap]; omega
  | succ h ih =>
    obtain ⟨x,s⟩ := x
    obtain ⟨y,t⟩ := y
    simp only [motion,Near,track] at e
    simp only [rank,rise,half,gap]
    rcases e with ⟨rfl,_⟩ | ⟨m,_⟩
    · omega
    · have d := ih m
      unfold gap at d
      omega

theorem same (h) (x y : State h) : cost h x y = 0 ↔ x = y := by
  induction h with
  | zero =>
    rw [cost,Fin.ext_iff]
    unfold gap; omega
  | succ h ih =>
    obtain ⟨x,s⟩ := x
    obtain ⟨y,t⟩ := y
    rw [cost,Nat.add_eq_zero_iff,ih,Prod.mk.injEq]
    apply and_congr_right
    rintro rfl
    simp only [track,gap,Fin.ext_iff]
    omega

theorem unit (h) {x y : State h} (m : motion h x y) (z : State h) :
    cost h x z ≤ cost h y z + 1 := by
  induction h with
  | zero =>
    simp only [motion,Near] at m
    simp only [cost,gap]; omega
  | succ h ih =>
    obtain ⟨x,s⟩ := x
    obtain ⟨y,t⟩ := y
    obtain ⟨z,u⟩ := z
    rw [motion] at m
    rw [cost,cost]
    rcases m with ⟨rfl,e⟩ | ⟨e,d⟩
    · unfold Near at e
      unfold track gap
      omega
    · rw [d]
      have := ih e z
      omega

private theorem step_toward (m a b : Nat) (ha : a < m) (hb : b < m) (ne : a ≠ b) :
    ∃ c, c < m ∧ Near a c ∧ between a c b := by
  unfold Near between
  by_cases h : a < b
  · exact ⟨a+1,by omega⟩
  · exact ⟨a-1,by omega⟩

private theorem adjust (r r' : Nat) (s t : Phase) (lt : r < r' ∨ r = r' ∧ s.val < t.val)
    (room : s.val < 3) :
    let u : Phase := ⟨s.val+1,by omega⟩
    Near s.val u.val ∧
    gap (track r s) (track r' t) = gap (track r u) (track r' t)+1 ∧
    between (rise r s) (rise r u) (rise r' t) := by
  refine ⟨.inl rfl,?_⟩
  simp only [track,rise,half,gap,between]
  omega

private theorem retreat (r r' : Nat) (s t : Phase) (lt : r' < r ∨ r = r' ∧ t.val < s.val)
    (room : 0 < s.val) :
    let u : Phase := ⟨s.val-1,by omega⟩
    Near s.val u.val ∧
    gap (track r s) (track r' t) = gap (track r u) (track r' t)+1 ∧
    between (rise r s) (rise r u) (rise r' t) := by
  simp only [Near,track,rise,half,gap,between]
  omega

/-- A geodesic can be chosen without reversing the output counter.
At an input change, first move to the appropriate end of the phase. -/
theorem greedy (h) (x y : State h) (ne : x ≠ y) :
    ∃ z, motion h x z ∧ cost h x y = cost h z y + 1 ∧
      between (rank h x) (rank h z) (rank h y) := by
  induction h with
  | zero =>
    obtain ⟨c,hc,e,b⟩ := step_toward 6 x.val y.val x.isLt y.isLt (fun j => ne (Fin.ext j))
    refine ⟨⟨c,hc⟩,e,?_⟩
    simp only [cost,rank,gap,half,between]
    unfold Near at e
    unfold between at b
    omega
  | succ h ih =>
    obtain ⟨x,s⟩ := x
    obtain ⟨y,t⟩ := y
    rw [Prod.exists]
    simp only [motion,cost,rank]
    have up (a : rank h x < rank h y ∨ rank h x = rank h y ∧ s.val < t.val)
        (b : s.val < 3) := adjust _ _ _ _ a b
    have down (a : rank h y < rank h x ∨ rank h x = rank h y ∧ t.val < s.val)
        (b : 0 < s.val) := retreat _ _ _ _ a b
    by_cases g : x = y
    · subst y
      have k : s.val ≠ t.val := fun e => ne (by rw [Fin.ext e])
      by_cases l : s.val < t.val
      · obtain ⟨u,v,w⟩ := up (.inr ⟨rfl,l⟩) (by omega)
        exact ⟨x,_,.inl ⟨rfl,u⟩,by rw [v,Nat.add_assoc],w⟩
      · obtain ⟨u,v,w⟩ := down (.inr ⟨rfl,by omega⟩) (by omega)
        exact ⟨x,_,.inl ⟨rfl,u⟩,by rw [v,Nat.add_assoc],w⟩
    obtain ⟨z,e,d,b⟩ := ih x y g
    have speed' := speed _ e
    unfold gap at speed'
    unfold between at b
    by_cases eq : rank h x = rank h z
    · exact ⟨z,s,.inr ⟨e,by rw [eq]⟩,by rw [d,eq]; omega,by rw [eq]; unfold between; omega⟩
    by_cases l : rank h x < rank h z
    · by_cases k : s.val < 3
      · obtain ⟨u,v,w⟩ := up (.inl (by omega)) k
        exact ⟨x,_,.inl ⟨rfl,u⟩,by rw [v,Nat.add_assoc],w⟩
      · have a : track (rank h x) s = track (rank h z) 0 := by simp [track]; omega
        refine ⟨z,0,.inr ⟨e,a⟩,by rw [d,a]; omega,?_⟩
        simp only [rise,half,between,Fin.val_zero]; omega
    · by_cases k : 0 < s.val
      · obtain ⟨u,v,w⟩ := down (.inl (by omega)) k
        exact ⟨x,_,.inl ⟨rfl,u⟩,by rw [v,Nat.add_assoc],w⟩
      · have a : track (rank h x) s = track (rank h z) 3 := by simp [track]; omega
        refine ⟨z,3,.inr ⟨e,a⟩,by rw [d,a]; omega,?_⟩
        simp only [rise,half,between]; omega

theorem extremes (h) : rank h (initial h) = 0 ∧ rank h (target h) = 3*2^h ∧
    cost h (initial h) (target h) + 4 = 9*2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    obtain ⟨a,b,d⟩ := ih
    simp [initial,target,rank,cost,rise,track,half,gap,a,b,Nat.pow_succ]
    omega

theorem span (h) : (∀ x, rank h x + 2 ≤ 5*2^h) ∧ rank h (last h) + 2 = 5*2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    constructor
    · rintro ⟨x,s⟩
      have := ih.1 x
      simp only [rank,rise,half,Nat.pow_succ]
      omega
    · simp only [last,rank,rise,half,Nat.pow_succ]
      omega

theorem hits (h k : Nat) (hk : k+2 ≤ 5*2^h) : ∃ x, rank h x = k := by
  induction h generalizing k with
  | zero =>
    have b : k ≤ 3 := by omega
    exact ⟨⟨2*k-1,by omega⟩,by simp only [rank,half]; omega⟩
  | succ h ih =>
    rw [Nat.pow_succ] at hk
    let r := min (k/2) (5*2^h-2)
    obtain ⟨x,hx⟩ := ih r (by unfold r; omega)
    let s : Phase := ⟨2*(k-2*r)-1,by unfold r; omega⟩
    exact ⟨(x,s),by simp only [s,rank,hx,rise,half]; unfold r; omega⟩

#print axioms ticks
#print axioms speed
#print axioms unit
#print axioms greedy
#print axioms extremes
#print axioms span
#print axioms hits
end Exchange.Seam
