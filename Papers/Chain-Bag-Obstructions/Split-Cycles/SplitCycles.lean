import Std

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

namespace SplitCycles

/- Only the ancestor laws needed from a rooted bag tree. -/
structure Tree (T : Type) where
  depth : T → Nat
  anc : T → T → Prop
  trans : ∀ {x y z}, anc x y → anc y z → anc x z
  along : ∀ {x y z}, anc x z → anc y z → depth x ≤ depth y → anc x y

variable {T : Type} {t : Tree T} {P Q : T → Prop} {a b : T}

structure Root (t : Tree T) (P : T → Prop) (a : T) : Prop where
  mem : P a
  above : ∀ {x}, P x → t.anc a x
  path : ∀ {x y}, P x → t.anc a y → t.anc y x → P y

def Meet (P Q : T → Prop) := ∃ x, P x ∧ Q x

theorem enter (p : Root t P a) (q : Root t Q b) (h : Meet P Q)
    (d : t.depth a ≤ t.depth b) : t.anc a b ∧ P b := by
  obtain ⟨x, hx, hy⟩ := h
  have ab := t.along (p.above hx) (q.above hy) d
  exact ⟨ab, p.path hx ab (q.above hy)⟩

private theorem glue (p : Root t P a) (q : Root t Q b) (h : Meet P Q)
    (d : t.depth a ≤ t.depth b) : Root t (fun x => P x ∨ Q x) a := by
  obtain ⟨ab, pb⟩ := enter p q h d
  refine ⟨.inl p.mem, ?_, ?_⟩
  · rintro x (px | qx)
    · exact p.above px
    · exact t.trans ab (q.above qx)
  · rintro x y (px | qx) ay yx
    · exact .inl (p.path px ay yx)
    · rcases Nat.le_total (t.depth y) (t.depth b) with yb | by'
      · exact .inl (p.path pb ay (t.along yx (q.above qx) yb))
      · exact .inr (q.path qx (t.along (q.above qx) yx by') yx)

theorem unionRoot (p : ∃ a, Root t P a) (q : ∃ b, Root t Q b) (h : Meet P Q) :
    ∃ c, Root t (fun x => P x ∨ Q x) c := by
  obtain ⟨a, pa⟩ := p
  obtain ⟨b, qb⟩ := q
  rcases Nat.le_total (t.depth a) (t.depth b) with ab | ba
  · exact ⟨a, glue pa qb h ab⟩
  · obtain ⟨x, px, qx⟩ := h
    exact ⟨b, by simpa only [or_comm] using glue qb pa ⟨x, qx, px⟩ ba⟩

private theorem deepest {I : Type} (d : I → Nat) (l : List I) (hne : l ≠ []) :
    ∃ i ∈ l, ∀ j ∈ l, d j ≤ d i := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    by_cases e : l = []
    · subst l; exact ⟨i, by simp, by simp⟩
    obtain ⟨k, hk, h⟩ := ih e
    rcases Nat.le_total (d i) (d k) with ik | ki
    · exact ⟨k, .tail _ hk, by simpa [ik] using h⟩
    · exact ⟨i, .head _, by simp; exact fun j hj => Nat.le_trans (h j hj) ki⟩

/-- No nonempty finite system of connected blocks can force two mutually
disjoint neighbours at every block. In particular this excludes alternating cycles. -/
theorem obstruction {I : Type} (t : Tree T) (l : List I) (hne : l ≠ [])
    (S : I → T → Prop) (roots : ∀ i ∈ l, ∃ a, Root t (S i) a)
    (forks : ∀ i ∈ l, ∃ j ∈ l, ∃ k ∈ l,
      Meet (S j) (S i) ∧ Meet (S k) (S i) ∧ ¬Meet (S j) (S k)) : False := by
  classical
  let r (i : I) (hi : i ∈ l) := Classical.choose (roots i hi)
  let d (i : I) := if hi : i ∈ l then t.depth (r i hi) else 0
  obtain ⟨i, hi, h⟩ := deepest d l hne
  have atRoot (j : I) (hj : j ∈ l) (m : Meet (S j) (S i)) : S j (r i hi) := by
    have le : t.depth (r j hj) ≤ t.depth (r i hi) := by simpa [d, hj, hi] using h j hj
    exact (enter (Classical.choose_spec (roots j hj))
      (Classical.choose_spec (roots i hi)) m le).2
  obtain ⟨j, hj, k, hk, u, v, w⟩ := forks i hi
  exact w ⟨r i hi, atRoot j hj u, atRoot k hk v⟩

def rows := [9, 17, 23, 34, 39, 66, 75]
abbrev incident (i j : Fin 7) := (rows[i.val]'i.isLt).testBit j.val = true
def next (k i : Nat) := if i + 1 = k then 0 else i + 1

def Hole (k : Nat) (r c : Nat → Fin 7) : Prop :=
  (∀ i j, i < j → j < k → r i ≠ r j ∧ c i ≠ c j) ∧
  ∀ i j, i < k → j < k → (incident (r i) (c j) ↔ i = j ∨ i = next k j)

abbrev High (x : Fin 7) := x = 2 ∨ x = 4 ∨ x = 6

private theorem middle :
    ∀ x i j a b : Fin 7, incident x i → incident x j →
      incident a i → ¬incident a j → incident b j → ¬incident b i → High x := by
  decide +kernel

private theorem shared :
    ∀ a b i : Fin 7, High a → High b → a ≠ b → incident a i → incident b i → i.val < 3 := by
  decide +kernel

private theorem nested :
    ∀ a b i j : Fin 7, High a → High b → i.val < 3 → j.val < 3 →
      incident a i → ¬incident a j → incident b j → incident b i := by
  decide +kernel

theorem chordalBipartite (k : Nat) (hk : 3 ≤ k) (r c : Nat → Fin 7) :
    ¬Hole k r c := by
  intro h
  have high (i : Nat) (hi : i < k) : High (r i) := by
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
  have e (i j : Nat) (hi : i < 3) (hj : j < 2) :
      incident (r i) (c j) ↔ i = j ∨ i = j + 1 := by
    rw [h.2 i j (by omega) (by omega), next, if_neg (by omega)]
  have small (j : Nat) (hj : j < 2) : (c j).val < 3 :=
    shared (r j) (r (j + 1)) (c j) (high j (by omega)) (high _ (by omega))
      (h.1 j (j + 1) (by omega) (by omega)).1
      ((e j j (by omega) hj).mpr (.inl rfl)) ((e (j + 1) j (by omega) hj).mpr (.inr rfl))
  have bad := nested (r 0) (r 2) (c 0) (c 1) (high 0 (by omega)) (high 2 (by omega))
    (small 0 (by decide)) (small 1 (by decide))
  rw [e 0 0 (by decide) (by decide), e 0 1 (by decide) (by decide),
    e 2 1 (by decide) (by decide), e 2 0 (by decide) (by decide)] at bad
  omega

def intersections : List Nat → List Nat
  | [] => [127]
  | r :: rs =>
    let rest := intersections rs
    rest ++ rest.map (r &&& ·)

def intents := (intersections rows).eraseDups

theorem panel : intents = [127, 75, 66, 39, 3, 2, 34, 23, 7, 17, 1, 0, 9] := by
  decide +kernel

abbrev below (a b : Nat) := a &&& b = a
abbrev cover (a b : Nat) :=
  a ∈ intents ∧ b ∈ intents ∧ a ≠ b ∧ below a b ∧
  ∀ z ∈ intents, below a z → below z b → z = a ∨ z = b

abbrev edge (a b : Nat) := cover a b ∨ cover b a
abbrev link (A B : List Nat) := ∃ a ∈ A, ∃ b ∈ B, edge a b
abbrev apart (A B : List Nat) := ∀ a ∈ A, ∀ b ∈ B, ¬below a b ∧ ¬below b a

def blocks := [[9, 17, 1], [34, 66, 2], [75], [23, 39, 7]]

def connected : List Nat → Bool
  | [] => false
  | [a] => decide (a ∈ intents)
  | a :: b :: bs => decide (a ∈ intents ∧ ∃ v ∈ b :: bs, edge a v) && connected (b :: bs)

theorem certificate : ∀ B ∈ blocks, connected B = true ∧
    ∃ A ∈ blocks, ∃ C ∈ blocks, link A B ∧ link C B ∧ apart A C := by
  decide +kernel

def region (bag : Nat → T → Prop) (B : List Nat) (x : T) := ∃ v ∈ B, bag v x

theorem noChainBags (t : Tree T) (bag : Nat → T → Prop)
    (trees : ∀ v ∈ intents, ∃ a, Root t (bag v) a)
    (edges : ∀ a b, cover a b → Meet (bag a) (bag b))
    (chains : ∀ a b x, bag a x → bag b x → below a b ∨ below b a) : False := by
  have touch (u v : Nat) (e : edge u v) : Meet (bag u) (bag v) := by
    rcases e with uv | vu
    · exact edges u v uv
    · obtain ⟨x, a', b'⟩ := edges v u vu
      exact ⟨x, b', a'⟩
  have connectedRegion (B : List Nat) (ok : connected B = true) :
      ∃ a, Root t (region bag B) a := by
    induction B with
    | nil => contradiction
    | cons u B ih =>
      cases B with
      | nil =>
        have eq : region bag [u] = bag u := by funext x; simp [region]
        rw [eq]
        exact trees u (by simpa [connected] using ok)
      | cons v vs =>
        simp only [connected, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨hu, w, hw, e⟩, tail⟩ := ok
        obtain ⟨x, ux, wx⟩ := touch u w e
        have eq : region bag (u :: v :: vs) = fun y => bag u y ∨ region bag (v :: vs) y := by
          funext y; simp [region]
        rw [eq]
        exact unionRoot (trees u hu) (ih tail) ⟨x, ux, w, hw, wx⟩
  have join (A B : List Nat) (h : link A B) : Meet (region bag A) (region bag B) := by
    obtain ⟨u, hu, v, hv, e⟩ := h
    obtain ⟨x, ux, vx⟩ := touch u v e
    exact ⟨x, ⟨u, hu, ux⟩, v, hv, vx⟩
  apply obstruction t blocks (by decide) (region bag)
  · exact fun B hb => connectedRegion B (certificate B hb).1
  · intro B hb
    obtain ⟨A, ha, C, hc, ab, cb, ac⟩ := (certificate B hb).2
    refine ⟨A, ha, C, hc, join A B ab, join C B cb, ?_⟩
    rintro ⟨x, ⟨u, hu, ux⟩, v, hv, vx⟩
    exact (chains u v x ux vx).elim (ac u hu v hv).1 (ac u hu v hv).2

#print axioms obstruction
#print axioms chordalBipartite
#print axioms panel
#print axioms certificate
#print axioms noChainBags

end SplitCycles
