import SeamDistance

namespace Exchange.Seam
variable {E X : Type} {G : Graph E} {p : Label → E} {x y : Mask E} {n k : Nat}
    {R C : X → X → Prop} {r : X → Nat} {d : X → X → Nat}

noncomputable def charge (p : Label → E) (x y : Mask E) : Nat := by
  classical
  exact if x ∘ p = y ∘ p then 0 else 1

/-- Observe just one edge of the triple. -/
def focus (p : Label → E) (j : Label) : Label → E := fun _ => p j

theorem focus_charge (p : Label → E) (j : Label) (x y : Mask E) :
    charge (focus p j) x y = if x (p j) = y (p j) then 0 else 1 := by
  have eq : x ∘ focus p j = y ∘ focus p j ↔ x (p j) = y (p j) :=
    ⟨fun e => congrFun e 0,fun e => funext fun _ => e⟩
  simp only [charge,eq]

/-- Two of every three successive unit rank changes toggle edge j. -/
def toggles (j : Label) (n : Nat) := (2*n + (j.val+1)%3)/3

theorem full_turns (j : Label) (n : Nat) : gap (toggles j 0) (toggles j (3*n)) = 2*n := by
  unfold gap toggles
  omega

/-- A walk of physical tours, with both number of exchanges and number of
changes of the actual selected subset of the designated three edges. -/
inductive Route (G : Graph E) (p : Label → E) : Mask E → Mask E → Nat → Nat → Prop where
  | nil {x} : G.Tour [] x → Route G p x x 0 0
  | cons {x y z n k} : G.Tour [] x → G.move x y → Route G p y z n k →
      Route G p x z (n+1) (charge p x y + k)

theorem Route.start (w : Route G p x y n k) : G.Tour [] x := by cases w <;> assumption

theorem counted : Walk (G.Tour []) G.move x y n ↔ ∃ k, Route G p x y n k := by
  constructor
  · intro w
    induction w with
    | nil a => exact ⟨0,.nil a⟩
    | cons a e _ ih => exact ih.elim fun _ h => ⟨_,.cons a e h⟩
  · rintro ⟨_,w⟩
    induction w with
    | nil a => exact .nil a
    | cons a e _ ih => exact .cons a e ih

structure Optimal (G : Graph E) (p : Label → E) (x y : Mask E) (n k : Nat) : Prop where
  attain : Route G p x y n k
  lower : ∀ i j, Route G p x y i j → n ≤ i ∧ k ≤ j

private theorem short_walk {P Q : X → Prop} {a b}
    (w : Walk P R a b n) (s : Q a) (t : Q b) (h : n < 2) : Walk Q R a b n := by
  cases w with
  | nil => exact .nil s
  | cons _ m tail =>
    cases tail with
    | nil => exact Walk.single s m t
    | cons => omega

theorem shortcut_budget {j} (s : G.Tour [] x) (t : G.Tour [] y) (bypass : G.Shortcut p x y j)
    (long : ∀ l, Walk (G.Tour []) G.move x y l → 2 ≤ l) (P : Mask E → Prop)
    (one : ∀ a, G.Tour [] a → P a) (two : ∀ a, G.Two a → P a) (budget) :
    Within P G.move x y budget ↔ 2 ≤ budget := by
  constructor
  · rintro ⟨l,w,h⟩
    by_cases f : l < 2
    · exact Nat.le_trans (long l (short_walk w s t f)) h
    · omega
  · intro h
    obtain ⟨m,d,_,u,v,_⟩ := bypass
    exact ⟨2,.cons (one _ s) u (Walk.single (two _ d) (Graph.reverse v) (one _ t)),h⟩

theorem two_budget (s : G.Tour [] x) (t : G.Tour [] y) (bypass : G.Shortcut p x y)
    (best : Optimal G p x y n k) (long : 2 ≤ n) (P : Mask E → Prop)
    (one : ∀ a, G.Tour [] a → P a) (two : ∀ a, G.Two a → P a) (budget) :
    Within P G.move x y budget ↔ 2 ≤ budget := by
  apply shortcut_budget s t bypass _ P one two
  intro l w
  obtain ⟨_,r⟩ := (counted (p := p)).mp w
  exact Nat.le_trans long (best.lower _ _ r).1

/-- Sufficient conditions for an exact metric inside each component.
`C` denotes agreement of the component invariant. -/
structure Rules (R C : X → X → Prop) (r : X → Nat) (d : X → X → Nat) : Prop where
  refl : ∀ i, C i i
  along : ∀ {i j l}, R i j → (C i l ↔ C j l)
  speed : ∀ {i j}, R i j → gap (r i) (r j) ≤ 1
  zero : ∀ i j, C i j → (d i j = 0 ↔ i = j)
  one : ∀ {i j l}, R i j → C i l → d i l ≤ d j l + 1
  closer : ∀ i j, C i j → i ≠ j →
    ∃ l, R i l ∧ d i j = d l j + 1 ∧ between (r i) (r l) (r j)

namespace Rules
variable (law : Rules R C r d) (M : Atlas G [] X R)
  (price : ∀ {i j}, R i j → charge p (M.tour i) (M.tour j) = gap (r i) (r j))
include law price

theorem lower {a b n k} (w : Route G p a b n k) {i j} (s : M.tour i = a) (t : M.tour j = b) :
    C i j ∧ d i j ≤ n ∧ gap (r i) (r j) ≤ k := by
  induction w generalizing i with
  | nil =>
    obtain rfl := M.inj _ _ (s.trans t.symm)
    exact ⟨law.refl _,by rw [(law.zero _ _ (law.refl _)).mpr rfl]; exact Nat.le_refl _,by simp [gap]⟩
  | @cons a b z n k _ e tail ih =>
    obtain ⟨l,h⟩ := M.onto _ tail.start
    obtain ⟨c,v,g⟩ := ih h t
    subst a b
    have m := (M.adj _ _).mp e
    have q := (law.along m).mpr c
    have f := law.one m q
    rw [price m]
    unfold gap at *
    exact ⟨q,by omega,by omega⟩

theorem optimal (i j) (c : C i j) :
    Optimal G p (M.tour i) (M.tour j) (d i j) (gap (r i) (r j)) := by
  refine ⟨?_,fun _ _ w => (law.lower M price w rfl rfl).2⟩
  generalize v : d i j = n
  induction n generalizing i with
  | zero =>
    obtain rfl := (law.zero i j c).mp v
    rw [show gap (r i) (r i) = 0 by simp [gap]]
    exact .nil (M.legal _)
  | succ n ih =>
    have ne : i ≠ j := fun e => by have := (law.zero _ _ c).mpr e; omega
    obtain ⟨l,m,h,g⟩ := law.closer i j c ne
    have t := ih l ((law.along m).mp c) (by omega)
    have pay : gap (r i) (r j) = charge p (M.tour i) (M.tour l) + gap (r l) (r j) := by
      rw [price m]
      unfold gap
      unfold between at g
      omega
    rw [pay]
    exact .cons (M.legal _) ((M.adj _ _).mpr m) t

omit price
variable (read : ∀ i, M.tour i ∘ p = signal (colour (r i)))
include read

theorem price_eq {i j} (m : R i j) : charge p (M.tour i) (M.tour j) = gap (r i) (r j) := by
  have h := law.speed m
  simp only [charge,read,signal_eq,mod_step h]
  unfold gap at *
  split <;> omega

theorem exact_route (i j) (c : C i j) :
    Optimal G p (M.tour i) (M.tour j) (d i j) (gap (r i) (r j)) :=
  law.optimal M (law.price_eq M read) i j c

theorem single_edge (i j) (c : C i j) (e : Label) :
    Optimal G (focus p e) (M.tour i) (M.tour j) (d i j) (gap (toggles e (r i)) (toggles e (r j))) := by
  have k : Rules R C (fun x => toggles e (r x)) d := {
    law with
    speed := by
      intro x y m
      have h := law.speed m
      unfold gap at h ⊢
      unfold toggles
      omega
    closer := by
      intro x y g ne
      obtain ⟨z,m,a,b⟩ := law.closer x y g ne
      refine ⟨z,m,a,?_⟩
      unfold between at b ⊢
      unfold toggles
      omega }
  refine k.optimal M ?_ i j c
  intro x y m
  have h := law.speed m
  rw [focus_charge,show M.tour x (p e) = _ from congrFun (read x) e,
    show M.tour y (p e) = _ from congrFun (read y) e]
  unfold gap at h ⊢
  have same (u v) : signal u e = signal v e ↔ (e.val ≠ u.val ↔ e.val ≠ v.val) := by
    rw [Bool.eq_iff_iff]
    simp only [signal,bne_iff_ne,Ne,Fin.ext_iff]
  simp only [same,colour,toggles]
  have index : e.val = 0 ∨ e.val = 1 ∨ e.val = 2 := by omega
  have residue : r x % 3 = 0 ∨ r x % 3 = 1 ∨ r x % 3 = 2 := by omega
  rcases index with v|v|v <;> rw [v] <;> rcases residue with u|u|u <;> split <;> omega

theorem reach_iff (i j) : Reach (G.Tour []) G.move (M.tour i) (M.tour j) ↔ C i j := by
  constructor
  · rintro ⟨n,w⟩
    obtain ⟨k,a⟩ := (counted (p := p)).mp w
    exact (law.lower M (law.price_eq M read) a rfl rfl).1
  · exact fun c => ⟨_,counted.mpr ⟨_,(law.exact_route M read _ _ c).attain⟩⟩
end Rules

namespace Serial
variable {h : Nat} (L : Serial h)

theorem rules (b : Box) : Rules (step h b) (fun _ _ => True) level distance :=
  ⟨fun _ => trivial,fun _ => Iff.rfl,rate,fun i j _ => dist_zero i j,
    fun m _ => unit_step m _,fun i j _ => advance i j⟩

theorem metric (i j : Place h L.b) : Optimal L.A.close L.A.port (L.M.tour i) (L.M.tour j)
    (distance i j) (gap (level i) (level j)) :=
  (rules L.b).exact_route L.M L.read _ _ trivial

theorem detour :
    ∃ s t, L.A.close.Tour [] s ∧ L.A.close.Tour [] t ∧
      s ∘ L.A.port = signal 0 ∧ t ∘ L.A.port = signal 0 ∧
      Optimal L.A.close L.A.port s t (9*2^h-4) (3*2^h) ∧
      ∀ n, (Within (fun x => L.A.close.Tour [] x ∨ L.A.close.Two x)
        L.A.close.move s t n ↔ 2 ≤ n) ∧
        (Within (deg L.A.close.rows) L.A.close.move s t n ↔ 2 ≤ n) := by
  let a := start h L.b
  let c := goal h L.b
  obtain ⟨s,t,d⟩ := marked h L.b
  have opt := L.metric a c
  have val : distance a c = 9*2^h-4 := by unfold a c; omega
  have pay : gap (level a) (level c) = 3*2^h := by simp [a,c,s,t,gap]
  rw [val,pay] at opt
  refine ⟨L.M.tour a,L.M.tour c,L.M.legal _,L.M.legal _,?_,?_,opt,?_⟩
  · rw [L.read,s]; rfl
  · rw [L.read,t]; exact congrArg signal (Fin.ext (by simp [colour]))
  · intro n
    have u := two_budget (L.M.legal _) (L.M.legal _) L.short opt
      (by have := Nat.two_pow_pos h; omega)
    exact ⟨u _ (fun _ => Or.inl) (fun _ => Or.inr) n,
      u _ (fun _ a => a.2.1) (fun _ a => a.1) n⟩

theorem fiber (i j : Place h L.b) :
    (∃ n, Route L.A.close L.A.port (L.M.tour i) (L.M.tour j) n 0) ↔ level i = level j := by
  have v := L.metric i j
  constructor
  · rintro ⟨_,w⟩
    have g := (v.lower _ _ w).2; unfold gap at g; omega
  · intro e
    exact ⟨_,by simpa [gap,e] using v.attain⟩

theorem range (b : Box) (n) : (∃ i : Place h b, level i = n) ↔ n+2 ≤ 5*2^h := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (span h).1 i.1
  · intro e
    obtain ⟨x,d⟩ := hits h n e
    exact ⟨(x,b.low),d⟩

private theorem cross {b : Box} (i j : Place h b) (a : Near (level i) (level j)) :
    ∃ x y, level x = level i ∧ level y = level j ∧ step h b x y := by
  generalize v : distance i j = n
  induction n generalizing i with
  | zero =>
    obtain rfl := (dist_zero i j).mp v
    unfold Near at a; omega
  | succ n ih =>
    have ne : i ≠ j := fun h => by have := (dist_zero _ _).mpr h; omega
    obtain ⟨l,m,d,g⟩ := advance i j ne
    by_cases k : level l = level i
    · rw [← k] at a ⊢
      exact ih l a (by omega)
    · unfold between at g; unfold Near at a
      exact ⟨i,l,rfl,by omega,m⟩

/-- Contract all connected fixed-output components and discard loops. -/
theorem quotient (u v : Nat) :
    (u ≠ v ∧ ∃ i j, level i = u ∧ level j = v ∧ L.A.close.move (L.M.tour i) (L.M.tour j)) ↔
      u+2 ≤ 5*2^h ∧ v+2 ≤ 5*2^h ∧ Near u v := by
  constructor
  · rintro ⟨d,i,j,rfl,rfl,m⟩
    have g := rate ((L.M.adj _ _).mp m)
    unfold gap at g
    exact ⟨(span h).1 i.1,(span h).1 j.1,by unfold Near; omega⟩
  · rintro ⟨a,b,e⟩
    obtain ⟨i,rfl⟩ := (range (h := h) L.b u).mpr a
    obtain ⟨j,rfl⟩ := (range (h := h) L.b v).mpr b
    obtain ⟨x,y,k,l,m⟩ := cross i j e
    unfold Near at e
    exact ⟨by omega,x,y,k,l,(L.M.adj _ _).mpr m⟩

#print axioms counted
#print axioms focus_charge
#print axioms full_turns
#print axioms Rules.lower
#print axioms Rules.exact_route
#print axioms Rules.single_edge
#print axioms metric
#print axioms detour
#print axioms fiber
#print axioms range
#print axioms quotient
end Serial
end Exchange.Seam
