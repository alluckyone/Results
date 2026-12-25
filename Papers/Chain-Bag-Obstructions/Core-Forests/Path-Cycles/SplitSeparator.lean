import Std

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096

namespace SplitCycles.AllSize

/-!
# All-size split-cycle matrices, cover cycles, and chain separators

For every `k ≥ 2` and arbitrary split flags `sx sy : Fin k → Bool` on the two
shores of `C_{2k}`, we define the split-cycle incidence matrix directly by its
columns and rows, define intents as arbitrary intersections of rows, and prove:

1. `chordalBipartite`: the incidence graph has no induced cycle of length `≥ 6`;
2. `isIntent_iff`: the row-intersection intents are in bijection with `Code`;
3. `intentCover_eval_iff`: exact characterization of the undirected cover graph;
4. `noChainBags`: no split-cycle matrix (`k ≥ 2`) admits a chain-bag model;
5. `separator_of_three_le`: for every `k ≥ 3`, every incomparable pair of intents
   is separated by a maximal `P`-chain `Cut`;
6. `c4_separator_iff` / `allSize_separator_iff`: for all `k ≥ 2`, every incomparable
   pair of intents admits a chain separator (equivalently, a maximal `P`-chain `Cut`)
   if and only if `3 ≤ k ∨ (k = 2 ∧ (∃ x, sx x = true) ∧ (∃ y, sy y = true))`.
-/

section Abstract

structure Cut {V : Type} (edge comp : V → V → Prop) (s t : V) where
  left : V → Prop
  right : V → Prop
  start : left s ∧ ¬right s
  finish : right t ∧ ¬left t
  cover : ∀ a b, edge a b → (left a ∧ left b) ∨ (right a ∧ right b)
  chain : ∀ a b, left a → right a → left b → right b → comp a b

def Cut.symm {V : Type} {edge comp : V → V → Prop} {s t : V}
    (esym : ∀ {a b}, edge a b → edge b a)
    (c : Cut edge comp s t) : Cut edge comp t s where
  left := c.right
  right := c.left
  start := c.finish
  finish := c.start
  cover a b h := (c.cover b a (esym h)).elim
    (fun ⟨lb, la⟩ => .inr ⟨la, lb⟩) (fun ⟨rb, ra⟩ => .inl ⟨ra, rb⟩)
  chain a b ar al br bl := c.chain a b al ar bl br

def Path {V : Type} (edge : V → V → Prop) (t : V) : V → List V → Prop
  | s, [] => edge s t
  | s, v :: vs => edge s v ∧ Path edge t v vs

theorem crosses {V : Type} {edge comp : V → V → Prop} {s t : V} (c : Cut edge comp s t)
    {vs : List V} (path : Path edge t s vs) : ∃ v ∈ vs, c.left v ∧ c.right v := by
  have step (us : List V) (x : V) (hx : c.left x ∧ ¬c.right x)
      (p : Path edge t x us) : ∃ v ∈ us, c.left v ∧ c.right v := by
    induction us generalizing x with
    | nil =>
      rcases c.cover x t p with h | h
      · exact (c.finish.2 h.2).elim
      · exact (hx.2 h.1).elim
    | cons u us ih =>
      obtain ⟨xu, tail⟩ := p
      have lu := ((c.cover x u xu).resolve_right fun h => hx.2 h.1).2
      by_cases ru : c.right u
      · exact ⟨u, .head _, lu, ru⟩
      · obtain ⟨v, hv, h⟩ := ih u ⟨lu, ru⟩ tail
        exact ⟨v, .tail _ hv, h⟩
  exact step vs s c.start path

/-- Chain separator in the undirected cover graph: a chain `C` avoiding `s` and `t`
such that no cover path from `s` to `t` avoids `C`. -/
def Avoids {V : Type} (C : V → Prop) (s : V) : List V → V → Prop
  | [], t => ¬C s ∧ ¬C t
  | v :: vs, t => ¬C s ∧ Avoids C v vs t

def ChainSeparates {V : Type} (edge comp : V → V → Prop) (C : V → Prop) (s t : V) : Prop :=
  s ≠ t ∧ ¬C s ∧ ¬C t ∧ (∀ a b, C a → C b → comp a b) ∧
    ∀ vs, Path edge t s vs → ∃ v ∈ vs, C v

private theorem pathSnoc {V : Type} {edge : V → V → Prop} {a b c : V} {vs : List V} :
    Path edge b a vs → edge b c → Path edge c a (vs ++ [b]) := by
  induction vs generalizing a with
  | nil => intro p e; exact ⟨p, e⟩
  | cons u us ih => intro ⟨au, tail⟩ e; exact ⟨au, ih tail e⟩

theorem cut_iff_chainSeparates {V : Type} {edge comp : V → V → Prop}
    (esym : ∀ {a b}, edge a b → edge b a) {s t : V} :
    Nonempty (Cut edge comp s t) ↔ ∃ C, ChainSeparates edge comp C s t := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => c.left v ∧ c.right v, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact c.finish.2 c.start.1
    · exact fun ⟨_, rs⟩ => c.start.2 rs
    · exact fun ⟨lt, _⟩ => c.finish.2 lt
    · exact fun a b ⟨la, ra⟩ ⟨lb, rb⟩ => c.chain a b la ra lb rb
    · exact fun vs p => crosses c p
  · rintro ⟨C, hne, hns, hnt, hch, hsep⟩
    let reach (v : V) : Prop := ¬C v ∧ (v = s ∨ ∃ vs, Path edge v s vs ∧ ∀ u ∈ vs, ¬C u)
    have step {a b : V} (ha : reach a) (hnb : ¬C b) (hab : edge a b) : reach b := by
      rcases ha with ⟨hna, rfl | ⟨vs, p, hav⟩⟩
      · exact ⟨hnb, .inr ⟨[], hab, by simp⟩⟩
      · refine ⟨hnb, .inr ⟨vs ++ [a], pathSnoc p hab, ?_⟩⟩
        intro u hu
        rcases List.mem_append.mp hu with h | h
        · exact hav u h
        · have : u = a := by simpa using h
          exact this ▸ hna
    have rs : reach s := ⟨hns, .inl rfl⟩
    have nrt : ¬reach t := by
      rintro ⟨_, h | ⟨vs, p, hav⟩⟩
      · exact hne h.symm
      · obtain ⟨v, hv, cv⟩ := hsep vs p
        exact hav v hv cv
    refine ⟨{
      left := fun v => C v ∨ reach v
      right := fun v => ¬reach v
      start := ⟨.inr rs, fun h => h rs⟩
      finish := ⟨nrt, fun h => h.elim hnt nrt⟩
      cover := fun a b hab => by
        by_cases ca : C a
        · by_cases rb : reach b
          · exact .inl ⟨.inl ca, .inr rb⟩
          · exact .inr ⟨fun ⟨hna, _⟩ => hna ca, rb⟩
        · by_cases cb : C b
          · by_cases ra : reach a
            · exact .inl ⟨.inr ra, .inl cb⟩
            · exact .inr ⟨ra, fun ⟨hnb, _⟩ => hnb cb⟩
          · by_cases ra : reach a
            · exact .inl ⟨.inr ra, .inr (step ra cb hab)⟩
            · refine .inr ⟨ra, fun rb => ra (step rb ca (esym hab))⟩
      chain := fun a b la ra lb rb =>
        hch a b (la.resolve_right ra) (lb.resolve_right rb)
    }⟩

/-- Rooted occurrence model of a chain-bag tree decomposition (matching `EightColumns.Model`). -/
structure Model (V T : Type) (valid : V → Prop) (edge comp : V → V → Prop) where
  depth : T → Nat
  anc : T → T → Prop
  trans : ∀ {x y z}, anc x y → anc y z → anc x z
  along : ∀ {x y z}, anc x z → anc y z → depth x ≤ depth y → anc x y
  root : V → T
  occ : V → T → Prop
  mem : ∀ v, valid v → occ v (root v)
  above : ∀ {v z}, occ v z → anc (root v) z
  path : ∀ {v y z}, occ v z → anc (root v) y → anc y z → occ v y
  covers : ∀ a b, edge a b → ∃ z, occ a z ∧ occ b z
  chains : ∀ a b z, occ a z → occ b z → comp a b

structure RootSubtree {T : Type} (depth : T → Nat) (anc : T → T → Prop)
    (P : T → Prop) (a : T) : Prop where
  mem : P a
  above : ∀ {x}, P x → anc a x
  path : ∀ {x y}, P x → anc a y → anc y x → P y

private theorem enterSubtree {T : Type} {d : T → Nat} {anc : T → T → Prop}
    (along : ∀ {x y z}, anc x z → anc y z → d x ≤ d y → anc x y)
    {P Q : T → Prop} {a b : T}
    (p : RootSubtree d anc P a) (q : RootSubtree d anc Q b)
    (h : ∃ x, P x ∧ Q x) (hle : d a ≤ d b) : anc a b ∧ P b := by
  obtain ⟨x, px, qx⟩ := h
  have ab := along (p.above px) (q.above qx) hle
  exact ⟨ab, p.path px ab (q.above qx)⟩

private theorem unionSubtree {T : Type} {d : T → Nat} {anc : T → T → Prop}
    (trans : ∀ {x y z}, anc x y → anc y z → anc x z)
    (along : ∀ {x y z}, anc x z → anc y z → d x ≤ d y → anc x y)
    {P Q : T → Prop}
    (p : ∃ a, RootSubtree d anc P a) (q : ∃ b, RootSubtree d anc Q b)
    (h : ∃ x, P x ∧ Q x) : ∃ c, RootSubtree d anc (fun x => P x ∨ Q x) c := by
  have half {P Q : T → Prop} {a b : T}
      (pa : RootSubtree d anc P a) (qb : RootSubtree d anc Q b)
      (m : ∃ x, P x ∧ Q x) (hle : d a ≤ d b) :
      RootSubtree d anc (fun x => P x ∨ Q x) a := by
    obtain ⟨ab, pb⟩ := enterSubtree @along pa qb m hle
    refine ⟨.inl pa.mem, ?_, ?_⟩
    · rintro x (px | qx)
      · exact pa.above px
      · exact trans ab (qb.above qx)
    · rintro x y (px | qx) ay yx
      · exact .inl (pa.path px ay yx)
      · rcases Nat.le_total (d y) (d b) with yb | by'
        · exact .inl (pa.path pb ay (along yx (qb.above qx) yb))
        · exact .inr (qb.path qx (along (qb.above qx) yx by') yx)
  obtain ⟨a, pa⟩ := p
  obtain ⟨b, qb⟩ := q
  rcases Nat.le_total (d a) (d b) with ab | ba
  · exact ⟨a, half pa qb h ab⟩
  · obtain ⟨x, px, qx⟩ := h
    exact ⟨b, by simpa only [or_comm] using half qb pa ⟨x, qx, px⟩ ba⟩

private theorem deepestFin : ∀ {m : Nat}, 0 < m → ∀ f : Fin m → Nat,
    ∃ i : Fin m, ∀ j : Fin m, f j ≤ f i
  | 0, hm, _ => by omega
  | n + 1, _, f => by
    by_cases hn : n = 0
    · subst hn
      exact ⟨⟨0, by omega⟩, fun j => by
        have : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst this; exact Nat.le_refl _⟩
    · obtain ⟨i, hi⟩ := deepestFin (by omega) (fun j : Fin n => f ⟨j.val, by omega⟩)
      let i' : Fin (n + 1) := ⟨i.val, by omega⟩
      let last : Fin (n + 1) := ⟨n, by omega⟩
      rcases Nat.le_total (f i') (f last) with h | h
      · refine ⟨last, fun j => ?_⟩
        by_cases hj : j.val = n
        · have : j = last := Fin.ext hj; subst this; exact Nat.le_refl _
        · exact Nat.le_trans (hi ⟨j.val, by omega⟩) h
      · refine ⟨i', fun j => ?_⟩
        by_cases hj : j.val = n
        · have : j = last := Fin.ext hj; subst this; exact h
        · exact hi ⟨j.val, by omega⟩

theorem blockObstruction {T : Type} {d : T → Nat} {anc : T → T → Prop}
    (along : ∀ {x y z}, anc x z → anc y z → d x ≤ d y → anc x y)
    {m : Nat} (hm : 0 < m) (S : Fin m → T → Prop)
    (roots : ∀ i, ∃ a, RootSubtree d anc (S i) a)
    (forks : ∀ i, ∃ j₁ j₂, (∃ x, S j₁ x ∧ S i x) ∧ (∃ x, S j₂ x ∧ S i x) ∧
      ¬∃ x, S j₁ x ∧ S j₂ x) : False := by
  classical
  let r (i : Fin m) := Classical.choose (roots i)
  obtain ⟨i, hi⟩ := deepestFin hm (fun j => d (r j))
  obtain ⟨j₁, j₂, m₁, m₂, hdisj⟩ := forks i
  have h₁ := (enterSubtree @along (Classical.choose_spec (roots j₁))
    (Classical.choose_spec (roots i)) m₁ (hi j₁)).2
  have h₂ := (enterSubtree @along (Classical.choose_spec (roots j₂))
    (Classical.choose_spec (roots i)) m₂ (hi j₂)).2
  exact hdisj ⟨r i, h₁, h₂⟩

end Abstract

section Matrix

def succMod {k : Nat} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

def predMod {k : Nat} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩

theorem succMod_predMod {k : Nat} (hk : 0 < k) (i : Fin k) :
    succMod hk (predMod hk i) = i := by
  have hilt := i.isLt
  apply Fin.ext
  simp only [succMod, predMod]
  by_cases hi : i.val = 0
  · rw [hi, Nat.zero_add]
    have h1 : k - 1 < k := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : k - 1 + 1 = k := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.val + k - 1 = (i.val - 1) + k := by omega
    have hlt : i.val - 1 < k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hilt]

theorem predMod_succMod {k : Nat} (hk : 0 < k) (i : Fin k) :
    predMod hk (succMod hk i) = i := by
  have hilt := i.isLt
  apply Fin.ext
  simp only [succMod, predMod]
  by_cases hi : i.val + 1 = k
  · rw [hi, Nat.mod_self, Nat.zero_add]
    have hlt : k - 1 < k := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hlt : i.val + 1 < k := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.val + 1 + k - 1 = i.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hilt]

theorem succMod_ne_self {k : Nat} (hk : 2 ≤ k) (i : Fin k) :
    succMod (by omega) i ≠ i := by
  have hilt := i.isLt
  intro h
  have hv := congrArg Fin.val h
  simp only [succMod] at hv
  by_cases hi : i.val + 1 = k
  · rw [hi, Nat.mod_self] at hv; omega
  · have hlt : i.val + 1 < k := by omega
    rw [Nat.mod_eq_of_lt hlt] at hv; omega

inductive Port {k : Nat} (s : Fin k → Bool) where
  | base (v : Fin k)
  | extra (v : Fin k) (h : s v = true)
  deriving DecidableEq

def Port.vertex {k : Nat} {s : Fin k → Bool} : Port s → Fin k
  | .base v => v
  | .extra v _ => v

inductive Edge (k : Nat) where
  | first (i : Fin k)
  | second (i : Fin k)
  deriving DecidableEq

def portX {k : Nat} (hk : 0 < k) (sx : Fin k → Bool) : Edge k → Port sx
  | .first i => .base i
  | .second i =>
    let j := succMod hk i
    if h : sx j = true then .extra j h else .base j

def portY {k : Nat} (sy : Fin k → Bool) : Edge k → Port sy
  | .first i => .base i
  | .second i => if h : sy i = true then .extra i h else .base i

theorem exists_edge_portX {k : Nat} (hk : 0 < k) (sx : Fin k → Bool) (p : Port sx) :
    ∃ e : Edge k, portX hk sx e = p := by
  cases p with
  | base x => exact ⟨.first x, rfl⟩
  | extra x hx =>
    refine ⟨.second (predMod hk x), ?_⟩
    simp only [portX, succMod_predMod hk x, hx, dite_true]

theorem exists_edge_portY {k : Nat} (sy : Fin k → Bool) (q : Port sy) :
    ∃ e : Edge k, portY sy e = q := by
  cases q with
  | base y => exact ⟨.first y, rfl⟩
  | extra y hy =>
    refine ⟨.second y, ?_⟩
    simp only [portY, hy, dite_true]

inductive Col (k : Nat) (sx sy : Fin k → Bool) where
  | port (p : Port sx)
  | tag (e : Edge k)
  | bridge (y : Fin k) (h : sy y = true)
  deriving DecidableEq

inductive Row (k : Nat) (sx sy : Fin k → Bool) where
  | high (q : Port sy)
  | priv (e : Edge k)
  | splitRow (x : Fin k) (h : sx x = true)
  deriving DecidableEq

def rowSet {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool) :
    Row k sx sy → Col k sx sy → Prop
  | .high _, .port _ => True
  | .high q, .tag e => portY sy e = q
  | .high q, .bridge y _ => q.vertex = y
  | .priv e, .port p => p = portX hk sx e
  | .priv e, .tag e' => e' = e
  | .priv _, .bridge _ _ => False
  | .splitRow x _, .port p => p.vertex = x
  | .splitRow _ _, .tag _ => False
  | .splitRow _ _, .bridge _ _ => False

def nextIdx (m i : Nat) : Nat := if i + 1 = m then 0 else i + 1
def prevIdx (m i : Nat) : Nat := if i = 0 then m - 1 else i - 1

def Hole {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool) (m : Nat)
    (r : Nat → Row k sx sy) (c : Nat → Col k sx sy) : Prop :=
  (∀ i j, i < j → j < m → r i ≠ r j ∧ c i ≠ c j) ∧
  ∀ i j, i < m → j < m → (rowSet hk sx sy (r i) (c j) ↔ i = j ∨ i = nextIdx m j)

private theorem prevIdx_spec {m : Nat} (hm : 3 ≤ m) (i : Nat) (hi : i < m) :
    prevIdx m i < m ∧ nextIdx m i < m ∧ nextIdx m (prevIdx m i) = i ∧
      prevIdx m i ≠ i ∧ prevIdx m i ≠ nextIdx m i ∧ nextIdx m i ≠ i := by
  dsimp only [prevIdx, nextIdx]
  split <;> split <;> split <;> omega

private theorem r_inj {k : Nat} {hk : 0 < k} {sx sy : Fin k → Bool} {m : Nat}
    {r : Nat → Row k sx sy} {c : Nat → Col k sx sy} (h : Hole hk sx sy m r c)
    {i j : Nat} (hi : i < m) (hj : j < m) (heq : r i = r j) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (h.1 i j hij hj).1
  · rfl
  · exact absurd heq.symm (h.1 j i hji hi).1

private theorem c_inj {k : Nat} {hk : 0 < k} {sx sy : Fin k → Bool} {m : Nat}
    {r : Nat → Row k sx sy} {c : Nat → Col k sx sy} (h : Hole hk sx sy m r c)
    {i j : Nat} (hi : i < m) (hj : j < m) (heq : c i = c j) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (h.1 i j hij hj).2
  · rfl
  · exact absurd heq.symm (h.1 j i hji hi).2

/-- Every split-cycle incidence matrix has chordal bipartite incidence graph. -/
theorem chordalBipartite {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (m : Nat) (hm : 3 ≤ m) (r : Nat → Row k sx sy) (c : Nat → Col k sx sy) :
    ¬Hole hk sx sy m r c := by
  intro h
  have noTag : ∀ j < m, ∀ e, c j ≠ .tag e := by
    intro j hj e hcj
    let j1 := nextIdx m j
    have hj1 : j1 < m := by dsimp [j1, nextIdx]; split <;> omega
    have hnej : j ≠ j1 := by dsimp [j1, nextIdx]; split <;> omega
    have inc0 : rowSet hk sx sy (r j) (c j) := (h.2 j j hj hj).mpr (.inl rfl)
    have inc1 : rowSet hk sx sy (r j1) (c j) := (h.2 j1 j hj1 hj).mpr (.inr rfl)
    rw [hcj] at inc0 inc1
    have tagRow : ∀ a, rowSet hk sx sy a (.tag e) → a = .priv e ∨ a = .high (portY sy e) := by
      rintro (q | e' | ⟨x, hx⟩) ha
      · exact .inr (congrArg Row.high ha.symm)
      · exact .inl (congrArg Row.priv ha.symm)
      · exact False.elim ha
    have checkPriv (a b : Nat) (ha : a < m) (hb : b < m) (hab : a ≠ b)
        (hra : r a = .priv e) (hrb : r b = .high (portY sy e))
        (hcb_a : ∀ l < m, rowSet hk sx sy (r a) (c l) → l = j ∨ rowSet hk sx sy (r b) (c l)) : False := by
      let p := prevIdx m a
      obtain ⟨hp, _, hpa, hpne, _, _⟩ := prevIdx_spec hm a ha
      have inc_p : rowSet hk sx sy (r a) (c p) := (h.2 a p ha hp).mpr (.inr hpa.symm)
      have inc_a : rowSet hk sx sy (r a) (c a) := (h.2 a a ha ha).mpr (.inl rfl)
      let l := if p = j then a else p
      have hl : l < m := by dsimp [l]; split <;> omega
      have hlj : l ≠ j := by dsimp [l]; split <;> omega
      have inc_al : rowSet hk sx sy (r a) (c l) := by
        dsimp [l]; split
        · exact inc_a
        · exact inc_p
      have inc_bl : rowSet hk sx sy (r b) (c l) := (hcb_a l hl inc_al).resolve_left hlj
      -- Now both `r a` and `r b` are incident to both `c j` and `c l` (`l ≠ j`), impossible for `m ≥ 3`!
      have ha_set : a = l ∨ a = nextIdx m l := (h.2 a l ha hl).mp inc_al
      have hb_set : b = l ∨ b = nextIdx m l := (h.2 b l hb hl).mp inc_bl
      have haj : a = j ∨ a = j1 := (h.2 a j ha hj).mp (by rw [hcj]; exact hra ▸ rfl)
      have hbj : b = j ∨ b = j1 := (h.2 b j hb hj).mp (by rw [hcj, hrb]; rfl)
      dsimp [j1, nextIdx] at ha_set hb_set haj hbj hlj hnej ⊢
      rcases ha_set with ha_set | ha_set <;> rcases hb_set with hb_set | hb_set <;>
        rcases haj with haj | haj <;> rcases hbj with hbj | hbj <;>
        (try split at ha_set) <;> (try split at hb_set) <;>
        (try split at haj) <;> (try split at hbj) <;> omega
    have priv_or_tag : ∀ a < m, r a = .priv e →
        ∀ l < m, rowSet hk sx sy (r a) (c l) → l = j ∨ rowSet hk sx sy (.high (portY sy e)) (c l) := by
      intro a _ hra l hl inc
      rw [hra] at inc
      cases hcl : c l with
      | port p => exact .inr trivial
      | tag e' =>
        rw [hcl] at inc
        have : c l = c j := by rw [hcl, hcj, inc]
        exact .inl (c_inj h hl hj this)
      | bridge y hy => rw [hcl] at inc; exact False.elim inc
    rcases tagRow (r j) inc0 with hr0 | hr0 <;> rcases tagRow (r j1) inc1 with hr1 | hr1
    · exact hnej (r_inj h hj hj1 (hr0.trans hr1.symm))
    · exact checkPriv j j1 hj hj1 hnej hr0 hr1 (fun l hl inc => hr1 ▸ priv_or_tag j hj hr0 l hl inc)
    · exact checkPriv j1 j hj1 hj hnej.symm hr1 hr0 (fun l hl inc => hr0 ▸ priv_or_tag j1 hj1 hr1 l hl inc)
    · exact hnej (r_inj h hj hj1 (hr0.trans hr1.symm))
  have noPriv : ∀ i < m, ∀ e, r i ≠ .priv e := by
    intro i hi e hri
    let p := prevIdx m i
    obtain ⟨hp, _, hpi, hpne, _, _⟩ := prevIdx_spec hm i hi
    have inc1 : rowSet hk sx sy (r i) (c p) := (h.2 i p hi hp).mpr (.inr hpi.symm)
    have inc2 : rowSet hk sx sy (r i) (c i) := (h.2 i i hi hi).mpr (.inl rfl)
    rw [hri] at inc1 inc2
    have colEq : ∀ d, rowSet hk sx sy (.priv e) d → (∀ e', d ≠ .tag e') → d = .port (portX hk sx e) := by
      rintro (p' | e' | ⟨y, hy⟩) hd hnt
      · exact congrArg Col.port hd
      · exact False.elim (hnt e' rfl)
      · exact False.elim hd
    have hc1 := colEq (c p) inc1 (noTag p hp)
    have hc2 := colEq (c i) inc2 (noTag i hi)
    exact hpne (c_inj h hp hi (hc1.trans hc2.symm))
  have allHigh : ∀ i < m, ∃ q, r i = .high q := by
    intro i hi
    cases hri : r i with
    | high q => exact ⟨q, rfl⟩
    | priv e => exact False.elim (noPriv i hi e hri)
    | splitRow x hx =>
      let p := prevIdx m i
      obtain ⟨hp, _, hpi, hpne, _, _⟩ := prevIdx_spec hm i hi
      have inc_ip : rowSet hk sx sy (r i) (c p) := (h.2 i p hi hp).mpr (.inr hpi.symm)
      have inc_ii : rowSet hk sx sy (r i) (c i) := (h.2 i i hi hi).mpr (.inl rfl)
      let i1 := nextIdx m i
      have hi1 : i1 < m := by dsimp [i1, nextIdx]; split <;> omega
      have hnei : i1 ≠ i := by dsimp [i1, nextIdx]; split <;> omega
      have inc_i1i : rowSet hk sx sy (r i1) (c i) := (h.2 i1 i hi1 hi).mpr (.inr rfl)
      have cp_port : ∃ px : Port sx, c p = .port px ∧ px.vertex = x := by
        rw [hri] at inc_ip
        cases hcp : c p with
        | port px => rw [hcp] at inc_ip; exact ⟨px, rfl, inc_ip⟩
        | tag e => rw [hcp] at inc_ip; exact False.elim inc_ip
        | bridge y hy => rw [hcp] at inc_ip; exact False.elim inc_ip
      have ci_port : ∃ px : Port sx, c i = .port px ∧ px.vertex = x := by
        rw [hri] at inc_ii
        cases hci : c i with
        | port px => rw [hci] at inc_ii; exact ⟨px, rfl, inc_ii⟩
        | tag e => rw [hci] at inc_ii; exact False.elim inc_ii
        | bridge y hy => rw [hci] at inc_ii; exact False.elim inc_ii
      obtain ⟨px1, hcp, _⟩ := cp_port
      obtain ⟨px2, hci, hx2⟩ := ci_port
      have hr1_high : ∃ q, r i1 = .high q := by
        cases hr1 : r i1 with
        | high q => exact ⟨q, rfl⟩
        | priv e => exact False.elim (noPriv i1 hi1 e hr1)
        | splitRow x' hx' =>
          rw [hr1, hci] at inc_i1i
          have hxx : x' = x := inc_i1i.symm.trans hx2
          subst hxx
          exact False.elim (hnei (r_inj h hi1 hi (hr1.trans hri.symm)))
      obtain ⟨q, hr1⟩ := hr1_high
      have inc_i1p : rowSet hk sx sy (r i1) (c p) := by rw [hr1, hcp]; trivial
      have hi1p := (h.2 i1 p hi1 hp).mp inc_i1p
      dsimp [p, prevIdx, i1, nextIdx] at hi1p hpi hpne hnei
      rcases hi1p with hi1p | hi1p <;> (try split at hpi) <;> (try split at hi1p) <;>
        (try split at hnei) <;> (try split at hpne) <;> omega
  have noPort : ∀ j < m, ∀ p, c j ≠ .port p := by
    intro j hj p hcj
    have h0 : 0 < m := by omega
    have h1 : 1 < m := by omega
    have h2 : 2 < m := by omega
    obtain ⟨q0, hr0⟩ := allHigh 0 h0
    obtain ⟨q1, hr1⟩ := allHigh 1 h1
    obtain ⟨q2, hr2⟩ := allHigh 2 h2
    have e0 := (h.2 0 j h0 hj).mp (by rw [hr0, hcj]; trivial)
    have e1 := (h.2 1 j h1 hj).mp (by rw [hr1, hcj]; trivial)
    have e2 := (h.2 2 j h2 hj).mp (by rw [hr2, hcj]; trivial)
    dsimp [nextIdx] at e0 e1 e2
    rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
      (try split at e0) <;> (try split at e1) <;> (try split at e2) <;> omega
  -- All columns in the hole are bridges, so adjacent high rows share the same Y-vertex.
  have sameY : ∀ j < m, ∀ q1 q2, r j = .high q1 → r (nextIdx m j) = .high q2 →
      q1.vertex = q2.vertex := by
    intro j hj q1 q2 hr1 hr2
    have hj1 : nextIdx m j < m := by dsimp [nextIdx]; split <;> omega
    have inc1 : rowSet hk sx sy (r j) (c j) := (h.2 j j hj hj).mpr (.inl rfl)
    have inc2 : rowSet hk sx sy (r (nextIdx m j)) (c j) := (h.2 _ j hj1 hj).mpr (.inr rfl)
    cases hcj : c j with
    | port p => exact False.elim (noPort j hj p hcj)
    | tag e => exact False.elim (noTag j hj e hcj)
    | bridge y hy =>
      rw [hr1, hcj] at inc1
      rw [hr2, hcj] at inc2
      exact inc1.trans inc2.symm
  obtain ⟨q0, hr0⟩ := allHigh 0 (by omega)
  obtain ⟨q1, hr1⟩ := allHigh 1 (by omega)
  obtain ⟨q2, hr2⟩ := allHigh 2 (by omega)
  have n0 : nextIdx m 0 = 1 := by dsimp [nextIdx]; rw [if_neg (by omega)]
  have n1 : nextIdx m 1 = 2 := by dsimp [nextIdx]; rw [if_neg (by omega)]
  have v01 : q0.vertex = q1.vertex := sameY 0 (by omega) q0 q1 hr0 (n0 ▸ hr1)
  have v12 : q1.vertex = q2.vertex := sameY 1 (by omega) q1 q2 hr1 (n1 ▸ hr2)
  -- At most two `Port sy` values can share the same `vertex`!
  have threePorts : ∀ a b d : Port sy, a.vertex = b.vertex → b.vertex = d.vertex →
      a = b ∨ a = d ∨ b = d := by
    rintro (y0 | ⟨y0, hy0⟩) (y1 | ⟨y1, hy1⟩) (y2 | ⟨y2, hy2⟩) hab hbd <;>
      simp only [Port.vertex] at hab hbd <;> subst hab <;> subst hbd <;> simp
  rcases threePorts q0 q1 q2 v01 v12 with hq | hq | hq
  · exact absurd (hr0.trans (hq ▸ hr1.symm)) (h.1 0 1 (by omega) (by omega)).1
  · exact absurd (hr0.trans (hq ▸ hr2.symm)) (h.1 0 2 (by omega) (by omega)).1
  · exact absurd (hr1.trans (hq ▸ hr2.symm)) (h.1 1 2 (by omega) (by omega)).1

end Matrix

section Lattice

theorem set_ext {α : Type} {A B : α → Prop} (h : ∀ x, A x ↔ B x) : A = B :=
  funext fun x => propext (h x)

def SubsetCol {k : Nat} {sx sy : Fin k → Bool} (A B : Col k sx sy → Prop) : Prop :=
  ∀ c, A c → B c

def interRows {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (R : Row k sx sy → Prop) : Col k sx sy → Prop :=
  fun c => ∀ r, R r → rowSet hk sx sy r c

def IsIntent {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (A : Col k sx sy → Prop) : Prop :=
  ∃ R, A = interRows hk sx sy R

inductive Code (k : Nat) (sx sy : Fin k → Bool) where
  | bot
  | portX (p : Port sx)
  | repX (x : Fin k) (h : sx x = true)
  | baseP
  | repY (y : Fin k) (h : sy y = true)
  | highY (q : Port sy)
  | priv (e : Edge k)
  | top
  deriving DecidableEq

def eval {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool) :
    Code k sx sy → Col k sx sy → Prop
  | .bot, _ => False
  | .portX p, c => c = .port p
  | .repX x _, .port p => p.vertex = x
  | .repX _ _, _ => False
  | .baseP, .port _ => True
  | .baseP, _ => False
  | .repY _ _, .port _ => True
  | .repY y _, .bridge y' _ => y' = y
  | .repY _ _, .tag _ => False
  | .highY _, .port _ => True
  | .highY q, .tag e => portY sy e = q
  | .highY q, .bridge y _ => q.vertex = y
  | .priv e, .port p => p = portX hk sx e
  | .priv e, .tag e' => e' = e
  | .priv _, .bridge _ _ => False
  | .top, _ => True

theorem isIntent_eval {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (u : Code k sx sy) : IsIntent (by omega) sx sy (eval (by omega) sx sy u) := by
  let hk : 0 < k := by omega
  let z0 : Fin k := ⟨0, by omega⟩
  let z1 : Fin k := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
  cases u with
  | bot =>
    refine ⟨fun r => r = .priv (.first z0) ∨ r = .priv (.first z1), set_ext fun c => ⟨fun h => False.elim h, fun h => ?_⟩⟩
    have h0 := h _ (.inl rfl)
    have h1 := h _ (.inr rfl)
    cases c with
    | port p =>
      dsimp [rowSet, portX] at h0 h1
      have : Port.base (s := sx) z0 = Port.base z1 := h0.symm.trans h1
      injection this with hzz
      exact hz01 hzz
    | tag e =>
      dsimp [rowSet] at h0 h1
      have : Edge.first z0 = Edge.first z1 := h0.symm.trans h1
      injection this with hzz
      exact hz01 hzz
    | bridge y hy => exact h0
  | portX p =>
    obtain ⟨e, he⟩ := exists_edge_portX hk sx p
    let y' := succMod hk (portY sy e).vertex
    have hy' : y' ≠ (portY sy e).vertex := succMod_ne_self hk2 _
    refine ⟨fun r => r = .priv e ∨ r = .high (.base y'), set_ext fun c => ?_⟩
    constructor
    · intro hc; subst hc
      rintro r (rfl | rfl)
      · dsimp [rowSet]; exact he.symm
      · trivial
    · intro h
      have h1 := h _ (.inl rfl)
      have h2 := h _ (.inr rfl)
      cases c with
      | port p' =>
        dsimp [rowSet] at h1
        rw [h1, he]
        rfl
      | tag e' =>
        dsimp [rowSet] at h1 h2
        subst h1
        have hv : (portY sy e').vertex = y' := by rw [h2]; rfl
        exact False.elim (hy' hv.symm)
      | bridge y hy => exact False.elim h1
  | repX x hx =>
    refine ⟨fun r => r = .splitRow x hx, set_ext fun c => ?_⟩
    constructor
    · intro hc r hr; subst hr
      cases c <;> exact hc
    · intro h
      have hs := h _ rfl
      cases c <;> exact hs
  | baseP =>
    refine ⟨fun r => r = .high (.base z0) ∨ r = .high (.base z1), set_ext fun c => ?_⟩
    constructor
    · intro hc r hr
      cases c with
      | port _ => rcases hr with rfl | rfl <;> trivial
      | tag _ => exact False.elim hc
      | bridge _ _ => exact False.elim hc
    · intro h
      have h0 := h _ (.inl rfl)
      have h1 := h _ (.inr rfl)
      cases c with
      | port _ => trivial
      | tag e =>
        dsimp [rowSet] at h0 h1
        have : Port.base (s := sy) z0 = Port.base z1 := h0.symm.trans h1
        injection this with hzz
        exact hz01 hzz
      | bridge y hy =>
        dsimp [rowSet, Port.vertex] at h0 h1
        exact hz01 (h0.trans h1.symm)
  | repY y hy =>
    refine ⟨fun r => r = .high (.base y) ∨ r = .high (.extra y hy), set_ext fun c => ?_⟩
    constructor
    · intro hc r hr
      cases c with
      | port _ => rcases hr with rfl | rfl <;> trivial
      | tag _ => exact False.elim hc
      | bridge y' hy' =>
        dsimp [eval] at hc; subst hc
        rcases hr with rfl | rfl <;> rfl
    · intro h
      have h0 := h _ (.inl rfl)
      have h1 := h _ (.inr rfl)
      cases c with
      | port _ => trivial
      | tag e =>
        dsimp [rowSet] at h0 h1
        have : Port.base y = Port.extra y hy := h0.symm.trans h1
        nomatch this
      | bridge y' hy' =>
        dsimp [rowSet, Port.vertex] at h0
        exact h0.symm
  | highY q =>
    refine ⟨fun r => r = .high q, set_ext fun c => ?_⟩
    constructor
    · intro hc r hr; subst hr; cases c <;> exact hc
    · intro h; have hq := h _ rfl; cases c <;> exact hq
  | priv e =>
    refine ⟨fun r => r = .priv e, set_ext fun c => ?_⟩
    constructor
    · intro hc r hr; subst hr; cases c <;> exact hc
    · intro h; have he := h _ rfl; cases c <;> exact he
  | top =>
    exact ⟨fun _ => False, set_ext fun _ => ⟨fun _ _ hr => False.elim hr, fun _ => trivial⟩⟩

theorem exists_code_of_interRows {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (R : Row k sx sy → Prop) :
    ∃ u : Code k sx sy, interRows (by omega) sx sy R = eval (by omega) sx sy u := by
  classical
  let hk : 0 < k := by omega
  let A := interRows hk sx sy R
  by_cases hpriv : ∃ e, R (.priv e)
  · obtain ⟨e, he⟩ := hpriv
    by_cases htag : A (.tag e)
    · refine ⟨.priv e, set_ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
      · have hpe := hc _ he
        cases c <;> exact hpe
      · cases c with
        | port p =>
          dsimp [eval] at hc; subst hc
          intro r hr
          have rte : rowSet hk sx sy r (.tag e) := htag r hr
          cases r with
          | high q => trivial
          | priv e' => dsimp [rowSet] at rte; subst rte; rfl
          | splitRow x hx => exact False.elim rte
        | tag e' => dsimp [eval] at hc; subst hc; exact htag
        | bridge _ _ => exact False.elim hc
    · by_cases hport : A (.port (portX hk sx e))
      · refine ⟨.portX (portX hk sx e), set_ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
        · have hpe := hc _ he
          cases c with
          | port p => dsimp [rowSet] at hpe; exact congrArg Col.port hpe
          | tag e' => dsimp [rowSet] at hpe; subst hpe; exact False.elim (htag hc)
          | bridge _ _ => exact False.elim hpe
        · dsimp [eval] at hc; subst hc; exact hport
      · refine ⟨.bot, set_ext fun c => ⟨fun hc => ?_, fun h => False.elim h⟩⟩
        have hpe := hc _ he
        cases c with
        | port p => dsimp [rowSet] at hpe; subst hpe; exact hport hc
        | tag e' => dsimp [rowSet] at hpe; subst hpe; exact htag hc
        | bridge _ _ => exact hpe
  · by_cases hsplit : ∃ x, ∃ hx : sx x = true, R (.splitRow x hx)
    · obtain ⟨x, hx, hs⟩ := hsplit
      by_cases hother : ∃ x', ∃ hx' : sx x' = true, R (.splitRow x' hx') ∧ x' ≠ x
      · obtain ⟨x', hx', hs', hne⟩ := hother
        refine ⟨.bot, set_ext fun c => ⟨fun hc => ?_, fun h => False.elim h⟩⟩
        have h1 := hc _ hs
        have h2 := hc _ hs'
        cases c with
        | port p =>
          dsimp [rowSet] at h1 h2
          exact hne (h2.symm.trans h1)
        | tag _ => exact h1
        | bridge _ _ => exact h1
      · refine ⟨.repX x hx, set_ext fun c => ⟨fun hc => ?_, fun hc r hr => ?_⟩⟩
        · have hs' := hc _ hs
          cases c <;> exact hs'
        · cases r with
          | high q =>
            cases c with
            | port _ => trivial
            | tag _ => exact False.elim hc
            | bridge _ _ => exact False.elim hc
          | priv e => exact False.elim (hpriv ⟨e, hr⟩)
          | splitRow x' hx' =>
            have hxx : x' = x := Classical.byContradiction fun hne =>
              hother ⟨x', hx', hr, hne⟩
            subst hxx
            cases c <;> exact hc
    · by_cases hhigh : ∃ q, R (.high q)
      · obtain ⟨q, hq⟩ := hhigh
        by_cases huniq : ∀ q', R (.high q') → q' = q
        · refine ⟨.highY q, set_ext fun c => ⟨fun hc => ?_, fun hc r hr => ?_⟩⟩
          · have hq' := hc _ hq
            cases c <;> exact hq'
          · cases r with
            | high q' => rw [huniq q' hr]; cases c <;> exact hc
            | priv e => exact False.elim (hpriv ⟨e, hr⟩)
            | splitRow x hx => exact False.elim (hsplit ⟨x, hx, hr⟩)
        · by_cases hsamev : ∀ q', R (.high q') → q'.vertex = q.vertex
          · have hnotall : ∃ q', R (.high q') ∧ q' ≠ q :=
              Classical.byContradiction fun hall =>
                huniq fun q' hq' => Classical.byContradiction fun hne => hall ⟨q', hq', hne⟩
            obtain ⟨q', hq', hneq⟩ := hnotall
            have hv : q'.vertex = q.vertex := hsamev q' hq'
            have hsy : sy q.vertex = true := by
              cases q with
              | extra y hy => exact hy
              | base y =>
                cases q' with
                | extra y' hy' => dsimp [Port.vertex] at hv; subst hv; exact hy'
                | base y' => dsimp [Port.vertex] at hv; subst hv; exact False.elim (hneq rfl)
            refine ⟨.repY q.vertex hsy, set_ext fun c => ⟨fun hc => ?_, fun hc r hr => ?_⟩⟩
            · have h1 := hc _ hq
              have h2 := hc _ hq'
              cases c with
              | port _ => trivial
              | tag e =>
                dsimp [rowSet] at h1 h2
                exact False.elim (hneq (h2.symm.trans h1))
              | bridge y' hy' =>
                dsimp [rowSet] at h1
                exact h1.symm
            · cases r with
              | high q'' =>
                have hv'' := hsamev q'' hr
                cases c with
                | port _ => trivial
                | tag _ => exact False.elim hc
                | bridge y' hy' =>
                  dsimp [eval] at hc
                  dsimp [rowSet]
                  exact hv''.trans hc.symm
              | priv e => exact False.elim (hpriv ⟨e, hr⟩)
              | splitRow x hx => exact False.elim (hsplit ⟨x, hx, hr⟩)
          · have hdiff : ∃ q', R (.high q') ∧ q'.vertex ≠ q.vertex :=
              Classical.byContradiction fun hall =>
                hsamev fun q' hq' => Classical.byContradiction fun hne => hall ⟨q', hq', hne⟩
            obtain ⟨q', hq', hnev⟩ := hdiff
            refine ⟨.baseP, set_ext fun c => ⟨fun hc => ?_, fun hc r hr => ?_⟩⟩
            · have h1 := hc _ hq
              have h2 := hc _ hq'
              cases c with
              | port _ => trivial
              | tag e =>
                dsimp [rowSet] at h1 h2
                have : q' = q := h2.symm.trans h1
                exact False.elim (hnev (congrArg Port.vertex this))
              | bridge y' hy' =>
                dsimp [rowSet] at h1 h2
                exact False.elim (hnev (h2.trans h1.symm))
            · cases r with
              | high _ =>
                cases c with
                | port _ => trivial
                | tag _ => exact False.elim hc
                | bridge _ _ => exact False.elim hc
              | priv e => exact False.elim (hpriv ⟨e, hr⟩)
              | splitRow x hx => exact False.elim (hsplit ⟨x, hx, hr⟩)
      · refine ⟨.top, set_ext fun c => ⟨fun _ => trivial, fun _ r hr => ?_⟩⟩
        cases r with
        | high q => exact False.elim (hhigh ⟨q, hr⟩)
        | priv e => exact False.elim (hpriv ⟨e, hr⟩)
        | splitRow x hx => exact False.elim (hsplit ⟨x, hx, hr⟩)

theorem isIntent_iff {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (A : Col k sx sy → Prop) :
    IsIntent (by omega) sx sy A ↔ ∃ u : Code k sx sy, A = eval (by omega) sx sy u := by
  constructor
  · rintro ⟨R, rfl⟩
    exact exists_code_of_interRows hk2 sx sy R
  · rintro ⟨u, rfl⟩
    exact isIntent_eval hk2 sx sy u

def codeLe {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool) :
    Code k sx sy → Code k sx sy → Prop
  | .bot, _ => True
  | .portX _, .bot => False
  | .portX p, .portX p' => p = p'
  | .portX p, .repX x _ => p.vertex = x
  | .portX _, .baseP => True
  | .portX _, .repY _ _ => True
  | .portX _, .highY _ => True
  | .portX p, .priv e => p = portX hk sx e
  | .portX _, .top => True
  | .repX x _, .repX x' _ => x = x'
  | .repX _ _, .baseP => True
  | .repX _ _, .repY _ _ => True
  | .repX _ _, .highY _ => True
  | .repX _ _, .top => True
  | .repX _ _, _ => False
  | .baseP, .baseP => True
  | .baseP, .repY _ _ => True
  | .baseP, .highY _ => True
  | .baseP, .top => True
  | .baseP, _ => False
  | .repY y _, .repY y' _ => y = y'
  | .repY y _, .highY q => q.vertex = y
  | .repY _ _, .top => True
  | .repY _ _, _ => False
  | .highY q, .highY q' => q = q'
  | .highY _, .top => True
  | .highY _, _ => False
  | .priv e, .priv e' => e = e'
  | .priv e, .highY q => portY sy e = q
  | .priv _, .top => True
  | .priv _, _ => False
  | .top, .top => True
  | .top, _ => False

theorem subset_eval_iff {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (u v : Code k sx sy) :
    SubsetCol (eval (by omega) sx sy u) (eval (by omega) sx sy v) ↔
      codeLe (by omega) sx sy u v := by
  let hk : 0 < k := by omega
  constructor
  · intro h
    cases u with
    | bot => trivial
    | portX p =>
      have hp := h (.port p) rfl
      cases v with
      | bot => exact hp
      | portX p' => injection hp
      | repX x _ => exact hp
      | baseP => trivial
      | repY _ _ => trivial
      | highY _ => trivial
      | priv e => exact hp
      | top => trivial
    | repX x hx =>
      have hb := h (.port (.base x)) rfl
      have he := h (.port (.extra x hx)) rfl
      cases v with
      | bot => exact hb
      | portX p' =>
        injection hb with hb'
        injection he with he'
        have : Port.base x = Port.extra x hx := hb'.trans he'.symm
        nomatch this
      | repX x' _ => exact hb
      | baseP => trivial
      | repY _ _ => trivial
      | highY _ => trivial
      | priv e =>
        dsimp [eval] at hb he
        have : Port.base x = Port.extra x hx := hb.trans he.symm
        nomatch this
      | top => trivial
    | baseP =>
      let z0 : Fin k := ⟨0, by omega⟩
      let z1 : Fin k := ⟨1, by omega⟩
      have hz01 : z0 ≠ z1 := by intro e; have := congrArg Fin.val e; dsimp [z0, z1] at this; omega
      have h0 := h (.port (.base z0)) trivial
      have h1 := h (.port (.base z1)) trivial
      cases v with
      | bot => exact h0
      | portX p' =>
        injection h0 with h0'
        injection h1 with h1'
        have : Port.base (s := sx) z0 = Port.base z1 := h0'.trans h1'.symm
        injection this with hzz
        exact hz01 hzz
      | repX x _ =>
        have hs := h (.port (.base (succMod hk x))) trivial
        dsimp [eval, Port.vertex] at hs
        exact succMod_ne_self hk2 x hs
      | baseP => trivial
      | repY _ _ => trivial
      | highY _ => trivial
      | priv e =>
        dsimp [eval] at h0 h1
        have : Port.base (s := sx) z0 = Port.base z1 := h0.trans h1.symm
        injection this with hzz
        exact hz01 hzz
      | top => trivial
    | repY y hy =>
      have hbr := h (.bridge y hy) rfl
      cases v with
      | bot => exact hbr
      | portX p => nomatch hbr
      | repX _ _ => exact hbr
      | baseP => exact hbr
      | repY y' _ => exact hbr
      | highY q => exact hbr
      | priv _ => exact hbr
      | top => trivial
    | highY q =>
      obtain ⟨e, he⟩ := exists_edge_portY sy q
      have ht := h (.tag e) he
      let y' := succMod hk (portX hk sx e).vertex
      have hp := h (.port (.base y')) trivial
      cases v with
      | bot => exact ht
      | portX _ => nomatch ht
      | repX _ _ => exact ht
      | baseP => exact ht
      | repY _ _ => exact ht
      | highY q' => dsimp [eval] at ht; exact he.symm.trans ht
      | priv e' =>
        dsimp [eval] at ht hp
        subst ht
        have : y' = (portX hk sx e).vertex := congrArg Port.vertex hp
        exact succMod_ne_self hk2 _ this
      | top => trivial
    | priv e =>
      have ht := h (.tag e) rfl
      cases v with
      | bot => exact ht
      | portX _ => nomatch ht
      | repX _ _ => exact ht
      | baseP => exact ht
      | repY _ _ => exact ht
      | highY q => exact ht
      | priv e' => exact ht
      | top => trivial
    | top =>
      let z0 : Fin k := ⟨0, by omega⟩
      let z1 : Fin k := ⟨1, by omega⟩
      have hz01 : z0 ≠ z1 := by intro e; have := congrArg Fin.val e; dsimp [z0, z1] at this; omega
      have ht0 := h (.tag (.first z0)) trivial
      have ht1 := h (.tag (.first z1)) trivial
      cases v with
      | bot => exact ht0
      | portX _ => nomatch ht0
      | repX _ _ => exact ht0
      | baseP => exact ht0
      | repY _ _ => exact ht0
      | highY q =>
        dsimp [eval, portY] at ht0 ht1
        have : Port.base (s := sy) z0 = Port.base z1 := ht0.trans ht1.symm
        injection this with hzz
        exact hz01 hzz
      | priv e' =>
        dsimp [eval] at ht0 ht1
        have : Edge.first z0 = Edge.first z1 := ht0.trans ht1.symm
        injection this with hzz
        exact hz01 hzz
      | top => trivial
  · intro h c hc
    cases u with
    | bot => exact False.elim hc
    | portX p =>
      dsimp [eval] at hc; subst hc
      cases v with
      | bot => exact False.elim h
      | portX p' => dsimp [codeLe] at h; subst h; rfl
      | repX x _ => exact h
      | baseP => trivial
      | repY _ _ => trivial
      | highY _ => trivial
      | priv e => exact h
      | top => trivial
    | repX x _ =>
      cases c with
      | tag _ => exact False.elim hc
      | bridge _ _ => exact False.elim hc
      | port p =>
        cases v with
        | repX x' _ => dsimp [codeLe] at h; subst h; exact hc
        | baseP => trivial
        | repY _ _ => trivial
        | highY _ => trivial
        | top => trivial
        | bot | portX _ | priv _ => exact False.elim h
    | baseP =>
      cases c with
      | tag _ => exact False.elim hc
      | bridge _ _ => exact False.elim hc
      | port _ =>
        cases v with
        | baseP | repY _ _ | highY _ | top => trivial
        | bot | portX _ | repX _ _ | priv _ => exact False.elim h
    | repY y _ =>
      cases v with
      | repY y' _ => dsimp [codeLe] at h; subst h; cases c <;> exact hc
      | highY q =>
        dsimp [codeLe] at h
        cases c with
        | port _ => trivial
        | tag _ => exact False.elim hc
        | bridge y' _ => dsimp [eval] at hc ⊢; exact h.trans hc.symm
      | top => trivial
      | bot | portX _ | repX _ _ | baseP | priv _ => exact False.elim h
    | highY q =>
      cases v with
      | highY q' => dsimp [codeLe] at h; subst h; exact hc
      | top => trivial
      | bot | portX _ | repX _ _ | baseP | repY _ _ | priv _ => exact False.elim h
    | priv e =>
      cases v with
      | priv e' => dsimp [codeLe] at h; subst h; exact hc
      | highY q =>
        dsimp [codeLe] at h
        cases c with
        | port _ => trivial
        | tag e' => dsimp [eval] at hc ⊢; subst hc; exact h
        | bridge _ _ => exact False.elim hc
      | top => trivial
      | bot | portX _ | repX _ _ | baseP | repY _ _ => exact False.elim h
    | top =>
      cases v with
      | top => trivial
      | bot | portX _ | repX _ _ | baseP | repY _ _ | highY _ | priv _ => exact False.elim h

theorem codeLe_refl {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool) (u : Code k sx sy) :
    codeLe (by omega) sx sy u u :=
  (subset_eval_iff hk2 sx sy u u).mp (fun _ hc => hc)

theorem codeLe_trans {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    {u v w : Code k sx sy}
    (h1 : codeLe (by omega) sx sy u v) (h2 : codeLe (by omega) sx sy v w) :
    codeLe (by omega) sx sy u w :=
  (subset_eval_iff hk2 sx sy u w).mp fun c hc =>
    (subset_eval_iff hk2 sx sy v w).mpr h2 c ((subset_eval_iff hk2 sx sy u v).mpr h1 c hc)

theorem codeLe_antisymm {k : Nat} {hk : 0 < k} {sx sy : Fin k → Bool}
    {u v : Code k sx sy} (h1 : codeLe hk sx sy u v) (h2 : codeLe hk sx sy v u) :
    u = v := by
  cases u <;> cases v <;> try exact False.elim h1
  all_goals try exact False.elim h2
  all_goals try rfl
  · exact congrArg Code.portX h1
  · dsimp [codeLe] at h1; subst h1; rfl
  · dsimp [codeLe] at h1; subst h1; rfl
  · exact congrArg Code.highY h1
  · exact congrArg Code.priv h1

theorem eval_injective {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    {u v : Code k sx sy}
    (h : eval (by omega) sx sy u = eval (by omega) sx sy v) : u = v := by
  have h1 : codeLe (by omega) sx sy u v := (subset_eval_iff hk2 sx sy u v).mp (fun c hc => h ▸ hc)
  have h2 : codeLe (by omega) sx sy v u := (subset_eval_iff hk2 sx sy v u).mp (fun c hc => h.symm ▸ hc)
  exact codeLe_antisymm h1 h2

def StrictSubsetCol {k : Nat} {sx sy : Fin k → Bool} (A B : Col k sx sy → Prop) : Prop :=
  SubsetCol A B ∧ ¬SubsetCol B A

def IntentCover {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (A B : Col k sx sy → Prop) : Prop :=
  IsIntent hk sx sy A ∧ IsIntent hk sx sy B ∧ StrictSubsetCol A B ∧
    ¬∃ C, IsIntent hk sx sy C ∧ StrictSubsetCol A C ∧ StrictSubsetCol C B

def codeLt {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (u v : Code k sx sy) : Prop :=
  codeLe hk sx sy u v ∧ ¬codeLe hk sx sy v u

theorem codeLt_iff_le_and_ne {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (u v : Code k sx sy) :
    codeLt (by omega) sx sy u v ↔ codeLe (by omega) sx sy u v ∧ u ≠ v := by
  constructor
  · rintro ⟨hle, hnle⟩
    exact ⟨hle, fun h => hnle (h ▸ codeLe_refl hk2 sx sy u)⟩
  · rintro ⟨hle, hne⟩
    exact ⟨hle, fun hge => hne (codeLe_antisymm hle hge)⟩

def codeCover {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool) :
    Code k sx sy → Code k sx sy → Prop
  | .bot, .portX _ => True
  | .portX p, .repX x _ => p.vertex = x
  | .portX p, .baseP => sx p.vertex = false
  | .portX p, .priv e => p = portX hk sx e
  | .repX _ _, .baseP => True
  | .baseP, .repY _ _ => True
  | .baseP, .highY q => sy q.vertex = false
  | .repY y _, .highY q => q.vertex = y
  | .highY _, .top => True
  | .priv e, .highY q => portY sy e = q
  | _, _ => False

theorem codeCover_iff {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (u v : Code k sx sy) :
    codeCover (by omega) sx sy u v ↔
      codeLt (by omega) sx sy u v ∧
        ¬∃ w, codeLt (by omega) sx sy u w ∧ codeLt (by omega) sx sy w v := by
  let hk : 0 < k := by omega
  let z0 : Fin k := ⟨0, hk⟩
  have mkLt : ∀ {a b}, codeLe hk sx sy a b → a ≠ b → codeLt hk sx sy a b :=
    fun hle hne => (codeLt_iff_le_and_ne hk2 sx sy _ _).mpr ⟨hle, hne⟩
  have unLt : ∀ {a b}, codeLt hk sx sy a b → codeLe hk sx sy a b ∧ a ≠ b :=
    fun h => (codeLt_iff_le_and_ne hk2 sx sy _ _).mp h
  constructor
  · intro hc
    cases u with
    | bot =>
      cases v with
      | portX p =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨_, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | bot => exact hne1 rfl
        | portX p' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | repX _ _ | baseP | repY _ _ | highY _ | priv _ | top => exact hle2
      | bot | repX _ _ | baseP | repY _ _ | highY _ | priv _ | top => exact False.elim hc
    | portX p =>
      cases v with
      | repX x hx =>
        refine ⟨mkLt hc (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | bot => exact hle1
        | portX p' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | repX x' hx' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | baseP | repY _ _ | highY _ | priv _ | top => exact hle2
      | baseP =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | bot => exact hle1
        | portX p' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | repX x hx =>
          dsimp [codeLe] at hle1; subst hle1
          dsimp [codeCover] at hc
          rw [hc] at hx; nomatch hx
        | baseP => exact hne2 rfl
        | repY _ _ | highY _ | priv _ | top => exact hle2
      | priv e =>
        refine ⟨mkLt hc (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | bot => exact hle1
        | portX p' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | priv e' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | repX _ _ | baseP | repY _ _ | highY _ | top => exact hle2
      | bot | portX _ | repY _ _ | highY _ | top => exact False.elim hc
    | repX x hx =>
      cases v with
      | baseP =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | repX x' _ => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | baseP => exact hne2 rfl
        | bot | portX _ | priv _ => exact hle1
        | repY _ _ | highY _ | top => exact hle2
      | bot | portX _ | repX _ _ | repY _ _ | highY _ | priv _ | top => exact False.elim hc
    | baseP =>
      cases v with
      | repY y hy =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | baseP => exact hne1 rfl
        | repY y' _ => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | bot | portX _ | repX _ _ | priv _ => exact hle1
        | highY _ | top => exact hle2
      | highY q =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | baseP => exact hne1 rfl
        | repY y hy =>
          dsimp [codeLe] at hle2; subst hle2
          dsimp [codeCover] at hc
          rw [hc] at hy; nomatch hy
        | highY q' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | bot | portX _ | repX _ _ | priv _ => exact hle1
        | top => exact hle2
      | bot | portX _ | repX _ _ | baseP | priv _ | top => exact False.elim hc
    | repY y hy =>
      cases v with
      | highY q =>
        refine ⟨mkLt hc (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | repY y' _ => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | highY q' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | bot | portX _ | repX _ _ | baseP | priv _ => exact hle1
        | top => exact hle2
      | bot | portX _ | repX _ _ | baseP | repY _ _ | priv _ | top => exact False.elim hc
    | highY q =>
      cases v with
      | top =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨_, hne2⟩ := unLt hw2
        cases w with
        | highY q' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | top => exact hne2 rfl
        | bot | portX _ | repX _ _ | baseP | repY _ _ | priv _ => exact hle1
      | bot | portX _ | repX _ _ | baseP | repY _ _ | highY _ | priv _ => exact False.elim hc
    | priv e =>
      cases v with
      | highY q =>
        refine ⟨mkLt hc (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | priv e' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | highY q' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | bot | portX _ | repX _ _ | baseP | repY _ _ => exact hle1
        | top => exact hle2
      | bot | portX _ | repX _ _ | baseP | repY _ _ | priv _ | top => exact False.elim hc
    | top => exact False.elim hc
  · rintro ⟨hlt, hmid⟩
    obtain ⟨hle, hne⟩ := unLt hlt
    cases u with
    | bot =>
      cases v with
      | bot => exact False.elim (hne rfl)
      | portX _ => trivial
      | repX x _ => exact False.elim (hmid ⟨.portX (.base x), mkLt trivial (by nofun), mkLt rfl (by nofun)⟩)
      | baseP => exact False.elim (hmid ⟨.portX (.base z0), mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | repY _ _ => exact False.elim (hmid ⟨.baseP, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | highY _ => exact False.elim (hmid ⟨.baseP, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | priv e => exact False.elim (hmid ⟨.portX (portX hk sx e), mkLt trivial (by nofun), mkLt rfl (by nofun)⟩)
      | top => exact False.elim (hmid ⟨.baseP, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
    | portX p =>
      cases v with
      | bot => exact hle
      | portX p' => dsimp [codeLe] at hle; subst hle; exact False.elim (hne rfl)
      | repX _ _ => exact hle
      | baseP =>
        dsimp [codeCover]
        cases hsx : sx p.vertex with
        | false => rfl
        | true => exact False.elim (hmid ⟨.repX p.vertex hsx, mkLt rfl (by nofun), mkLt trivial (by nofun)⟩)
      | repY _ _ => exact False.elim (hmid ⟨.baseP, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | highY _ => exact False.elim (hmid ⟨.baseP, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | priv _ => exact hle
      | top => exact False.elim (hmid ⟨.baseP, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
    | repX x _ =>
      cases v with
      | repX x' _ => dsimp [codeLe] at hle; subst hle; exact False.elim (hne rfl)
      | baseP => trivial
      | repY _ _ => exact False.elim (hmid ⟨.baseP, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | highY _ => exact False.elim (hmid ⟨.baseP, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | top => exact False.elim (hmid ⟨.baseP, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | bot | portX _ | priv _ => exact hle
    | baseP =>
      cases v with
      | baseP => exact False.elim (hne rfl)
      | repY _ _ => trivial
      | highY q =>
        dsimp [codeCover]
        cases hsy : sy q.vertex with
        | false => rfl
        | true => exact False.elim (hmid ⟨.repY q.vertex hsy, mkLt trivial (by nofun), mkLt rfl (by nofun)⟩)
      | top => exact False.elim (hmid ⟨.highY (.base z0), mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | bot | portX _ | repX _ _ | priv _ => exact hle
    | repY y _ =>
      cases v with
      | repY y' _ => dsimp [codeLe] at hle; subst hle; exact False.elim (hne rfl)
      | highY _ => exact hle
      | top => exact False.elim (hmid ⟨.highY (.base y), mkLt rfl (by nofun), mkLt trivial (by nofun)⟩)
      | bot | portX _ | repX _ _ | baseP | priv _ => exact hle
    | highY q =>
      cases v with
      | highY q' => dsimp [codeLe] at hle; subst hle; exact False.elim (hne rfl)
      | top => trivial
      | bot | portX _ | repX _ _ | baseP | repY _ _ | priv _ => exact hle
    | priv e =>
      cases v with
      | priv e' => dsimp [codeLe] at hle; subst hle; exact False.elim (hne rfl)
      | highY _ => exact hle
      | top => exact False.elim (hmid ⟨.highY (portY sy e), mkLt rfl (by nofun), mkLt trivial (by nofun)⟩)
      | bot | portX _ | repX _ _ | baseP | repY _ _ => exact hle
    | top =>
      cases v with
      | top => exact False.elim (hne rfl)
      | bot | portX _ | repX _ _ | baseP | repY _ _ | highY _ | priv _ => exact hle

theorem strictSubset_eval_iff {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (u v : Code k sx sy) :
    StrictSubsetCol (eval (by omega) sx sy u) (eval (by omega) sx sy v) ↔
      codeLt (by omega) sx sy u v := by
  dsimp [StrictSubsetCol, codeLt]
  rw [subset_eval_iff hk2 sx sy u v, subset_eval_iff hk2 sx sy v u]

theorem intentCover_eval_iff {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (u v : Code k sx sy) :
    IntentCover (by omega) sx sy (eval (by omega) sx sy u) (eval (by omega) sx sy v) ↔
      codeCover (by omega) sx sy u v := by
  rw [codeCover_iff hk2 sx sy u v]
  dsimp [IntentCover]
  rw [strictSubset_eval_iff hk2 sx sy u v]
  constructor
  · rintro ⟨_, _, hlt, hmid⟩
    refine ⟨hlt, fun ⟨w, hw1, hw2⟩ => hmid ⟨eval (by omega) sx sy w, isIntent_eval hk2 sx sy w, ?_, ?_⟩⟩
    · exact (strictSubset_eval_iff hk2 sx sy u w).mpr hw1
    · exact (strictSubset_eval_iff hk2 sx sy w v).mpr hw2
  · rintro ⟨hlt, hmid⟩
    refine ⟨isIntent_eval hk2 sx sy u, isIntent_eval hk2 sx sy v, hlt, ?_⟩
    rintro ⟨C, hC, h1, h2⟩
    obtain ⟨w, rfl⟩ := (isIntent_iff hk2 sx sy C).mp hC
    exact hmid ⟨w, (strictSubset_eval_iff hk2 sx sy u w).mp h1,
      (strictSubset_eval_iff hk2 sx sy w v).mp h2⟩

def codeEdge {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool) (u v : Code k sx sy) : Prop :=
  codeCover hk sx sy u v ∨ codeCover hk sx sy v u

def codeComp {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool) (u v : Code k sx sy) : Prop :=
  codeLe hk sx sy u v ∨ codeLe hk sx sy v u

theorem codeEdge_symm {k : Nat} {hk : 0 < k} {sx sy : Fin k → Bool}
    {u v : Code k sx sy} (h : codeEdge hk sx sy u v) : codeEdge hk sx sy v u :=
  h.elim .inr .inl

theorem codeComp_symm {k : Nat} {hk : 0 < k} {sx sy : Fin k → Bool}
    {u v : Code k sx sy} (h : codeComp hk sx sy u v) : codeComp hk sx sy v u :=
  h.elim .inr .inl

private def inBlockX {k : Nat} (sx : Fin k → Bool) {sy : Fin k → Bool}
    (x : Fin k) : Code k sx sy → Prop
  | .portX p => p.vertex = x
  | .repX x' _ => x' = x
  | .priv (.first x') => x' = x
  | _ => False

private def inBlockY {k : Nat} {sx : Fin k → Bool} (sy : Fin k → Bool)
    (y : Fin k) : Code k sx sy → Prop
  | .highY q => q.vertex = y
  | .repY y' _ => y' = y
  | .priv (.second y') => y' = y
  | _ => False

theorem Model.subtree {V T : Type} {valid : V → Prop} {edge comp : V → V → Prop}
    (M : Model V T valid edge comp) {v : V} (hv : valid v) :
    ∃ a, RootSubtree M.depth M.anc (M.occ v) a :=
  ⟨M.root v, ⟨M.mem v hv, fun h => M.above h, fun h ay yx => M.path h ay yx⟩⟩

theorem noCodeChainBags {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool) {T : Type}
    (M : Model (Code k sx sy) T (fun _ => True) (codeEdge (by omega) sx sy) (codeComp (by omega) sx sy)) :
    False := by
  let hk : 0 < k := by omega
  let coreX (x : Fin k) (t : T) : Prop :=
    if h : sx x = true then
      (M.occ (.portX (.base x)) t ∨ M.occ (.repX x h) t) ∨ M.occ (.portX (.extra x h)) t
    else
      M.occ (.portX (.base x)) t
  let blockX (x : Fin k) (t : T) : Prop :=
    coreX x t ∨ M.occ (.priv (.first x)) t
  let coreY (y : Fin k) (t : T) : Prop :=
    if h : sy y = true then
      (M.occ (.highY (.base y)) t ∨ M.occ (.repY y h) t) ∨ M.occ (.highY (.extra y h)) t
    else
      M.occ (.highY (.base y)) t
  let blockY (y : Fin k) (t : T) : Prop :=
    coreY y t ∨ M.occ (.priv (.second y)) t
  have coreX_base : ∀ x t, M.occ (.portX (.base x)) t → coreX x t := by
    intro x t hb; dsimp [coreX]; split
    · exact .inl (.inl hb)
    · exact hb
  have coreY_base : ∀ y t, M.occ (.highY (.base y)) t → coreY y t := by
    intro y t hb; dsimp [coreY]; split
    · exact .inl (.inl hb)
    · exact hb
  have rootX : ∀ x, ∃ a, RootSubtree M.depth M.anc (blockX x) a := by
    intro x
    have hcore : ∃ a, RootSubtree M.depth M.anc (coreX x) a := by
      dsimp [coreX]
      split
      · next hx =>
        obtain ⟨t1, ht1a, ht1b⟩ := M.covers (.portX (.base x)) (.repX x hx) (.inl rfl)
        have u1 := unionSubtree @M.trans @M.along
          (M.subtree (v := .portX (.base x)) trivial) (M.subtree (v := .repX x hx) trivial) ⟨t1, ht1a, ht1b⟩
        obtain ⟨t2, ht2a, ht2b⟩ := M.covers (.portX (.extra x hx)) (.repX x hx) (.inl rfl)
        exact unionSubtree @M.trans @M.along u1 (M.subtree (v := .portX (.extra x hx)) trivial)
          ⟨t2, .inr ht2b, ht2a⟩
      · exact M.subtree (v := .portX (.base x)) trivial
    obtain ⟨t, hta, htb⟩ := M.covers (.portX (.base x)) (.priv (.first x)) (.inl rfl)
    exact unionSubtree @M.trans @M.along hcore (M.subtree (v := .priv (.first x)) trivial)
      ⟨t, coreX_base x t hta, htb⟩
  have rootY : ∀ y, ∃ a, RootSubtree M.depth M.anc (blockY y) a := by
    intro y
    have hcore : ∃ a, RootSubtree M.depth M.anc (coreY y) a := by
      dsimp [coreY]
      split
      · next hy =>
        obtain ⟨t1, ht1a, ht1b⟩ := M.covers (.repY y hy) (.highY (.base y)) (.inl rfl)
        have u1 := unionSubtree @M.trans @M.along
          (M.subtree (v := .highY (.base y)) trivial) (M.subtree (v := .repY y hy) trivial) ⟨t1, ht1b, ht1a⟩
        obtain ⟨t2, ht2a, ht2b⟩ := M.covers (.repY y hy) (.highY (.extra y hy)) (.inl rfl)
        exact unionSubtree @M.trans @M.along u1 (M.subtree (v := .highY (.extra y hy)) trivial)
          ⟨t2, .inr ht2a, ht2b⟩
      · exact M.subtree (v := .highY (.base y)) trivial
    let q := portY sy (.second y)
    have hq_core : ∀ t, M.occ (.highY q) t → coreY y t := by
      intro t hbt
      dsimp [q, portY, coreY] at hbt ⊢
      split
      · next hy => rw [dif_pos hy] at hbt; exact .inr hbt
      · next hy => rw [dif_neg hy] at hbt; exact hbt
    obtain ⟨t, hta, htb⟩ := M.covers (.priv (.second y)) (.highY q) (.inl rfl)
    exact unionSubtree @M.trans @M.along hcore (M.subtree (v := .priv (.second y)) trivial)
      ⟨t, hq_core t htb, hta⟩
  have memX : ∀ x t, blockX x t → ∃ u, inBlockX sx x u ∧ M.occ u t := by
    intro x t ht
    rcases ht with hc | hp
    · dsimp [coreX] at hc
      split at hc
      · next hx =>
        rcases hc with (hb | hr) | he
        · exact ⟨.portX (.base x), rfl, hb⟩
        · exact ⟨.repX x hx, rfl, hr⟩
        · exact ⟨.portX (.extra x hx), rfl, he⟩
      · exact ⟨.portX (.base x), rfl, hc⟩
    · exact ⟨.priv (.first x), rfl, hp⟩
  have memY : ∀ y t, blockY y t → ∃ u, inBlockY sy y u ∧ M.occ u t := by
    intro y t ht
    rcases ht with hc | hp
    · dsimp [coreY] at hc
      split at hc
      · next hy =>
        rcases hc with (hb | hr) | he
        · exact ⟨.highY (.base y), rfl, hb⟩
        · exact ⟨.repY y hy, rfl, hr⟩
        · exact ⟨.highY (.extra y hy), rfl, he⟩
      · exact ⟨.highY (.base y), rfl, hc⟩
    · exact ⟨.priv (.second y), rfl, hp⟩
  have disjX : ∀ {x1 x2 : Fin k}, x1 ≠ x2 → ¬∃ t, blockX x1 t ∧ blockX x2 t := by
    intro x1 x2 hne ⟨t, h1, h2⟩
    obtain ⟨u, hu, hbu⟩ := memX x1 t h1
    obtain ⟨v, hv, hbv⟩ := memX x2 t h2
    have hcomp := M.chains u v t hbu hbv
    have heq : x1 = x2 := by
      have half : ∀ {a b} {xa xb : Fin k}, inBlockX sx xa a → inBlockX sx xb b →
          codeLe hk sx sy a b → xa = xb := by
        intro a b xa xb ha hb hle
        cases a with
        | portX pa =>
          cases b with
          | portX pb => dsimp [codeLe] at hle; subst hle; exact ha.symm.trans hb
          | repX xb' _ => dsimp [codeLe, inBlockX] at ha hb hle; exact ha.symm.trans (hle.trans hb)
          | priv eb =>
            cases eb with
            | first xb' =>
              dsimp [codeLe, portX, inBlockX] at ha hb hle
              rw [hle] at ha; exact ha.symm.trans hb
            | second _ => exact False.elim hb
          | bot | baseP | repY _ _ | highY _ | top =>
            first | exact False.elim hle | exact False.elim hb
        | repX xa' _ =>
          cases b with
          | repX xb' _ => dsimp [codeLe, inBlockX] at ha hb hle; exact ha.symm.trans (hle.trans hb)
          | bot | portX _ | baseP | repY _ _ | highY _ | priv _ | top =>
            first | exact False.elim hle | exact False.elim hb
        | priv ea =>
          cases ea with
          | first xa' =>
            cases b with
            | priv eb =>
              cases eb with
              | first xb' =>
                dsimp [codeLe, inBlockX] at ha hb hle
                injection hle with hxx
                exact ha.symm.trans (hxx.trans hb)
              | second _ => exact False.elim hb
            | bot | portX _ | repX _ _ | baseP | repY _ _ | highY _ | top =>
              first | exact False.elim hle | exact False.elim hb
          | second _ => exact False.elim ha
        | bot | baseP | repY _ _ | highY _ | top => exact False.elim ha
      rcases hcomp with hle | hge
      · exact half hu hv hle
      · exact (half hv hu hge).symm
    exact hne heq
  have disjY : ∀ {y1 y2 : Fin k}, y1 ≠ y2 → ¬∃ t, blockY y1 t ∧ blockY y2 t := by
    intro y1 y2 hne ⟨t, h1, h2⟩
    obtain ⟨u, hu, hbu⟩ := memY y1 t h1
    obtain ⟨v, hv, hbv⟩ := memY y2 t h2
    have hcomp := M.chains u v t hbu hbv
    have heq : y1 = y2 := by
      have half : ∀ {a b} {ya yb : Fin k}, inBlockY sy ya a → inBlockY sy yb b →
          codeLe hk sx sy a b → ya = yb := by
        intro a b ya yb ha hb hle
        cases a with
        | highY qa =>
          cases b with
          | highY qb => dsimp [codeLe] at hle; subst hle; exact ha.symm.trans hb
          | bot | portX _ | repX _ _ | baseP | repY _ _ | priv _ | top =>
            first | exact False.elim hle | exact False.elim hb
        | repY ya' _ =>
          cases b with
          | repY yb' _ => dsimp [codeLe, inBlockY] at ha hb hle; exact ha.symm.trans (hle.trans hb)
          | highY qb => dsimp [codeLe, inBlockY] at ha hb hle; exact ha.symm.trans (hle.symm.trans hb)
          | bot | portX _ | repX _ _ | baseP | priv _ | top =>
            first | exact False.elim hle | exact False.elim hb
        | priv ea =>
          cases ea with
          | first _ => exact False.elim ha
          | second ya' =>
            cases b with
            | highY qb =>
              dsimp [codeLe, portY, inBlockY] at ha hb hle
              subst hle
              split at hb <;> dsimp [Port.vertex] at hb <;> exact ha.symm.trans hb
            | priv eb =>
              cases eb with
              | first _ => exact False.elim hb
              | second yb' =>
                dsimp [codeLe, inBlockY] at ha hb hle
                injection hle with hyy
                exact ha.symm.trans (hyy.trans hb)
            | bot | portX _ | repX _ _ | baseP | repY _ _ | top =>
              first | exact False.elim hle | exact False.elim hb
        | bot | portX _ | repX _ _ | baseP | top => exact False.elim ha
      rcases hcomp with hle | hge
      · exact half hu hv hle
      · exact (half hv hu hge).symm
    exact hne heq
  have meetXY : ∀ i : Fin k, ∃ t, blockX i t ∧ blockY i t := by
    intro i
    obtain ⟨t, h1, h2⟩ := M.covers (.priv (.first i)) (.highY (.base i)) (.inl rfl)
    exact ⟨t, .inr h1, .inl (coreY_base i t h2)⟩
  have meetYX : ∀ i : Fin k, ∃ t, blockY i t ∧ blockX (succMod hk i) t := by
    intro i
    let p := portX hk sx (.second i)
    have hp_core : ∀ t, M.occ (.portX p) t → coreX (succMod hk i) t := by
      intro t hbt
      dsimp [p, portX, coreX] at hbt ⊢
      split
      · next hs => rw [dif_pos hs] at hbt; exact .inr hbt
      · next hs => rw [dif_neg hs] at hbt; exact hbt
    obtain ⟨t, h1, h2⟩ := M.covers (.portX p) (.priv (.second i)) (.inl rfl)
    exact ⟨t, .inr h2, .inl (hp_core t h1)⟩
  let S (r : Fin (2 * k)) : T → Prop :=
    if r.val % 2 = 0 then blockX ⟨r.val / 2, by omega⟩ else blockY ⟨r.val / 2, by omega⟩
  have hroots : ∀ r, ∃ a, RootSubtree M.depth M.anc (S r) a := by
    intro r; dsimp [S]; split
    · exact rootX _
    · exact rootY _
  have hforks : ∀ r, ∃ j1 j2, (∃ t, S j1 t ∧ S r t) ∧ (∃ t, S j2 t ∧ S r t) ∧
      ¬∃ t, S j1 t ∧ S j2 t := by
    intro r
    have hr := r.isLt
    let i : Fin k := ⟨r.val / 2, by omega⟩
    by_cases heven : r.val % 2 = 0
    · let y1 := predMod hk i
      let j1 : Fin (2 * k) := ⟨2 * y1.val + 1, by have := y1.isLt; omega⟩
      let j2 : Fin (2 * k) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
      have hSr : S r = blockX i := by dsimp [S]; rw [if_pos heven]
      have hSj1 : S j1 = blockY y1 := by
        dsimp [S, j1]
        rw [if_neg (by omega)]
        exact congrArg blockY (Fin.ext (by dsimp; omega))
      have hSj2 : S j2 = blockY i := by
        dsimp [S, j2]
        rw [if_neg (by omega)]
        exact congrArg blockY (Fin.ext (by dsimp; omega))
      refine ⟨j1, j2, ?_, ?_, ?_⟩
      · rw [hSj1, hSr]
        obtain ⟨t, ht1, ht2⟩ := meetYX y1
        rw [succMod_predMod hk i] at ht2
        exact ⟨t, ht1, ht2⟩
      · rw [hSj2, hSr]
        obtain ⟨t, ht1, ht2⟩ := meetXY i
        exact ⟨t, ht2, ht1⟩
      · rw [hSj1, hSj2]
        apply disjY
        intro heq
        have := congrArg (succMod hk) heq
        rw [succMod_predMod hk i] at this
        exact succMod_ne_self hk2 i this.symm
    · let x2 := succMod hk i
      let j1 : Fin (2 * k) := ⟨2 * i.val, by have := i.isLt; omega⟩
      let j2 : Fin (2 * k) := ⟨2 * x2.val, by have := x2.isLt; omega⟩
      have hSr : S r = blockY i := by dsimp [S]; rw [if_neg heven]
      have hSj1 : S j1 = blockX i := by
        dsimp [S, j1]
        rw [if_pos (by omega)]
        exact congrArg blockX (Fin.ext (by dsimp; omega))
      have hSj2 : S j2 = blockX x2 := by
        dsimp [S, j2]
        rw [if_pos (by omega)]
        exact congrArg blockX (Fin.ext (by dsimp; omega))
      refine ⟨j1, j2, ?_, ?_, ?_⟩
      · rw [hSj1, hSr]
        exact meetXY i
      · rw [hSj2, hSr]
        obtain ⟨t, ht1, ht2⟩ := meetYX i
        exact ⟨t, ht2, ht1⟩
      · rw [hSj1, hSj2]
        exact disjX (succMod_ne_self hk2 i).symm
  exact blockObstruction @M.along (by omega) S hroots hforks

def intentEdge {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (A B : Col k sx sy → Prop) : Prop :=
  IntentCover hk sx sy A B ∨ IntentCover hk sx sy B A

def intentComp {k : Nat} {sx sy : Fin k → Bool}
    (A B : Col k sx sy → Prop) : Prop :=
  SubsetCol A B ∨ SubsetCol B A

/-- Every split-cycle matrix of cycle half-length `k ≥ 2` has NO chain-bag model on its
actual row-intersection intent lattice. -/
theorem noChainBags {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool) {T : Type}
    (M : Model (Col k sx sy → Prop) T (IsIntent (by omega) sx sy)
      (intentEdge (by omega) sx sy) intentComp) :
    False := by
  let ev := eval (by omega) sx sy
  refine noCodeChainBags hk2 sx sy (T := T)
    { depth := M.depth
      anc := M.anc
      trans := M.trans
      along := M.along
      root := fun u => M.root (ev u)
      occ := fun u t => M.occ (ev u) t
      mem := fun u _ => M.mem (ev u) (isIntent_eval hk2 sx sy u)
      above := fun h => M.above h
      path := fun h ay yx => M.path h ay yx
      covers := fun u v he => by
        apply M.covers (ev u) (ev v)
        rcases he with hc | hc
        · exact .inl ((intentCover_eval_iff hk2 sx sy u v).mpr hc)
        · exact .inr ((intentCover_eval_iff hk2 sx sy v u).mpr hc)
      chains := fun u v t hu hv => by
        rcases M.chains (ev u) (ev v) t hu hv with h | h
        · exact .inl ((subset_eval_iff hk2 sx sy u v).mp h)
        · exact .inr ((subset_eval_iff hk2 sx sy v u).mp h) }

end Lattice

section Separators

def isHub {k : Nat} {sx sy : Fin k → Bool} : Code k sx sy → Prop
  | .bot | .baseP | .top => True
  | _ => False

def inGamma {k : Nat} {sx sy : Fin k → Bool} (u : Code k sx sy) : Prop :=
  ¬isHub u

def isXSide {k : Nat} {sx sy : Fin k → Bool} : Code k sx sy → Prop
  | .portX _ | .repX _ _ => True
  | _ => False

def isYSide {k : Nat} {sx sy : Fin k → Bool} : Code k sx sy → Prop
  | .repY _ _ | .highY _ => True
  | _ => False

private theorem codeLe_top {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (v : Code k sx sy) : codeLe hk sx sy v .top := by
  cases v <;> trivial

def PChain {k : Nat} {sx sy : Fin k → Bool} (p : Port sx) (q : Port sy) :
    Code k sx sy → Prop
  | .bot => True
  | .portX p' => p' = p
  | .repX x _ => p.vertex = x
  | .baseP => True
  | .repY y _ => q.vertex = y
  | .highY q' => q' = q
  | .priv _ => False
  | .top => True

theorem pChain_comp {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (p : Port sx) (q : Port sy) {u v : Code k sx sy}
    (hu : PChain p q u) (hv : PChain p q v) : codeComp hk sx sy u v := by
  cases u with
  | bot => exact .inl trivial
  | top => exact .inr (codeLe_top hk sx sy v)
  | priv _ => exact False.elim hu
  | portX p' =>
    dsimp [PChain] at hu; subst hu
    cases v with
    | bot => exact .inr trivial
    | portX p'' => dsimp [PChain] at hv; subst hv; exact .inl rfl
    | repX x _ => exact .inl hv
    | baseP | repY _ _ | highY _ | top => exact .inl trivial
    | priv _ => exact False.elim hv
  | repX x _ =>
    dsimp [PChain] at hu; subst hu
    cases v with
    | bot => exact .inr trivial
    | portX p'' => dsimp [PChain] at hv; subst hv; exact .inr rfl
    | repX x' _ => exact .inl hv
    | baseP | repY _ _ | highY _ | top => exact .inl trivial
    | priv _ => exact False.elim hv
  | baseP =>
    cases v with
    | bot | portX _ | repX _ _ => exact .inr trivial
    | baseP | repY _ _ | highY _ | top => exact .inl trivial
    | priv _ => exact False.elim hv
  | repY y _ =>
    dsimp [PChain] at hu; subst hu
    cases v with
    | bot | portX _ | repX _ _ | baseP => exact .inr trivial
    | repY y' _ => exact .inl hv
    | highY q' => dsimp [PChain] at hv; subst hv; exact .inl rfl
    | top => exact .inl trivial
    | priv _ => exact False.elim hv
  | highY q' =>
    dsimp [PChain] at hu; subst hu
    cases v with
    | bot | portX _ | repX _ _ | baseP => exact .inr trivial
    | repY y' _ => exact .inr hv
    | highY q'' => dsimp [PChain] at hv; subst hv; exact .inl rfl
    | top => exact .inl trivial
    | priv _ => exact False.elim hv

theorem pChain_maximal {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (p : Port sx) (q : Port sy) {w : Code k sx sy}
    (h : ∀ u, PChain p q u → codeComp hk sx sy w u) : PChain p q w := by
  cases w with
  | bot | baseP | top => trivial
  | priv e =>
    rcases h .baseP trivial with h1 | h2 <;> exact False.elim (by assumption)
  | portX p' =>
    rcases h (.portX p) rfl with h1 | h2
    · exact h1
    · exact h2.symm
  | repX x _ =>
    rcases h (.portX p) rfl with h1 | h2
    · exact False.elim h1
    · exact h2
  | repY y _ =>
    rcases h (.highY q) rfl with h1 | h2
    · exact h1
    · exact False.elim h2
  | highY q' =>
    rcases h (.highY q) rfl with h1 | h2
    · exact h1
    · exact h2.symm

def pickPortX {k : Nat} {sx sy : Fin k → Bool} : Code k sx sy → Fin k → Port sx
  | .portX p, _ => p
  | .repX x _, _ => .base x
  | _, d => .base d

def pickPortY {k : Nat} {sx sy : Fin k → Bool} : Code k sx sy → Fin k → Port sy
  | .highY q, _ => q
  | .repY y _, _ => .base y
  | _, d => .base d

private theorem mem_pChain_pickX {k : Nat} {sx sy : Fin k → Bool}
    {wX : Code k sx sy} (hX : isXSide wX) (d : Fin k) (q : Port sy) :
    PChain (pickPortX wX d) q wX := by
  cases wX <;> try exact False.elim hX
  all_goals rfl

private theorem mem_pChain_pickY {k : Nat} {sx sy : Fin k → Bool}
    {wY : Code k sx sy} (hY : isYSide wY) (p : Port sx) (d : Fin k) :
    PChain p (pickPortY wY d) wY := by
  cases wY <;> try exact False.elim hY
  all_goals rfl

/-- Strong `P`-chain cut certificate: a `Cut` separating `s` and `t` whose separator
`L ∩ R` lies inside `PChain p q \ {s, t}` for a maximal `P`-chain `PChain p q`. -/
def HasPChainCut {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (s t : Code k sx sy) : Prop :=
  ∃ (p : Port sx) (q : Port sy) (c : Cut (codeEdge hk sx sy) (codeComp hk sx sy) s t),
    ∀ u, c.left u → c.right u → PChain p q u ∧ u ≠ s ∧ u ≠ t

theorem hasPChainCut_symm {k : Nat} {hk : 0 < k} {sx sy : Fin k → Bool}
    {s t : Code k sx sy} (h : HasPChainCut hk sx sy s t) :
    HasPChainCut hk sx sy t s := by
  obtain ⟨p, q, c, hc⟩ := h
  exact ⟨p, q, c.symm (@codeEdge_symm k hk sx sy), fun u rt lt =>
    let ⟨hpq, hns, hnt⟩ := hc u lt rt
    ⟨hpq, hnt, hns⟩⟩

private theorem priv_hasPChainCut {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (s : Code k sx sy) (e : Edge k) (hinc : ¬codeComp hk sx sy s (.priv e)) :
    HasPChainCut hk sx sy s (.priv e) := by
  let p := portX hk sx e
  let q := portY sy e
  have hns_priv : s ≠ .priv e := fun h => hinc (.inl (by subst h; rfl))
  have hns_p : s ≠ .portX p := fun h => hinc (.inl (by subst h; rfl))
  have hns_q : s ≠ .highY q := fun h => hinc (.inr (by subst h; rfl))
  let R (u : Code k sx sy) : Prop := u = .priv e ∨ u = .portX p ∨ u = .highY q
  refine ⟨p, q,
    { left := fun u => u ≠ .priv e
      right := R
      start := ⟨hns_priv, by rintro (h | h | h) <;> contradiction⟩
      finish := ⟨.inl rfl, fun h => h rfl⟩
      cover := fun a b hab => by
        by_cases ha : a = .priv e
        · subst ha
          refine .inr ⟨.inl rfl, ?_⟩
          rcases hab with hc | hc
          · cases b <;> try exact False.elim hc
            dsimp [codeCover] at hc; subst hc; exact .inr (.inr rfl)
          · cases b <;> try exact False.elim hc
            dsimp [codeCover] at hc; subst hc; exact .inr (.inl rfl)
        · by_cases hb : b = .priv e
          · subst hb
            refine .inr ⟨?_, .inl rfl⟩
            rcases hab with hc | hc
            · cases a <;> try exact False.elim hc
              dsimp [codeCover] at hc; subst hc; exact .inr (.inl rfl)
            · cases a <;> try exact False.elim hc
              dsimp [codeCover] at hc; subst hc; exact .inr (.inr rfl)
          · exact .inl ⟨ha, hb⟩
      chain := fun a b la ra lb rb => by
        have ha' : PChain p q a := by
          rcases ra with rfl | rfl | rfl
          · exact False.elim (la rfl)
          · rfl
          · rfl
        have hb' : PChain p q b := by
          rcases rb with rfl | rfl | rfl
          · exact False.elim (lb rfl)
          · rfl
          · rfl
        exact pChain_comp hk sx sy p q ha' hb'
    }, ?_⟩
  intro u lu ru
  rcases ru with rfl | rfl | rfl
  · exact False.elim (lu rfl)
  · exact ⟨rfl, hns_p.symm, by nofun⟩
  · exact ⟨rfl, hns_q.symm, by nofun⟩

def theta {k : Nat} {sx sy : Fin k → Bool} : Code k sx sy → Nat
  | .portX (.extra i _) => 12 * i.val
  | .repX i _ => 12 * i.val + 1
  | .portX (.base i) => 12 * i.val + 2
  | .priv (.first i) => 12 * i.val + 4
  | .highY (.base i) => 12 * i.val + 6
  | .repY i _ => 12 * i.val + 7
  | .highY (.extra i _) => 12 * i.val + 8
  | .priv (.second i) => 12 * i.val + 10
  | .bot | .baseP | .top => 12 * k

private theorem theta_inj_gamma {k : Nat} {sx sy : Fin k → Bool}
    {u v : Code k sx sy} (hu : inGamma u) (hv : inGamma v) (h : theta u = theta v) :
    u = v := by
  have finEq : ∀ {a b : Fin k}, a.val = b.val → a = b := fun hab => Fin.ext hab
  cases u with
  | bot | baseP | top => exact False.elim (hu trivial)
  | portX pu =>
    cases pu with
    | extra i hi =>
      cases v with
      | bot | baseP | top => exact False.elim (hv trivial)
      | portX pv =>
        cases pv with
        | extra j _ => dsimp [theta] at h; have := finEq (by omega : i.val = j.val); subst this; rfl
        | base _ => dsimp [theta] at h; omega
      | repX _ _ | repY _ _ => dsimp [theta] at h; omega
      | priv ev => cases ev <;> (dsimp [theta] at h; omega)
      | highY qv => cases qv <;> (dsimp [theta] at h; omega)
    | base i =>
      cases v with
      | bot | baseP | top => exact False.elim (hv trivial)
      | portX pv =>
        cases pv with
        | extra _ _ => dsimp [theta] at h; omega
        | base j => dsimp [theta] at h; have := finEq (by omega : i.val = j.val); subst this; rfl
      | repX _ _ | repY _ _ => dsimp [theta] at h; omega
      | priv ev => cases ev <;> (dsimp [theta] at h; omega)
      | highY qv => cases qv <;> (dsimp [theta] at h; omega)
  | repX i hi =>
    cases v with
    | bot | baseP | top => exact False.elim (hv trivial)
    | repX j _ => dsimp [theta] at h; have := finEq (by omega : i.val = j.val); subst this; rfl
    | repY _ _ => dsimp [theta] at h; omega
    | portX pv => cases pv <;> (dsimp [theta] at h; omega)
    | priv ev => cases ev <;> (dsimp [theta] at h; omega)
    | highY qv => cases qv <;> (dsimp [theta] at h; omega)
  | priv eu =>
    cases eu with
    | first i =>
      cases v with
      | bot | baseP | top => exact False.elim (hv trivial)
      | priv ev =>
        cases ev with
        | first j => dsimp [theta] at h; have := finEq (by omega : i.val = j.val); subst this; rfl
        | second _ => dsimp [theta] at h; omega
      | repX _ _ | repY _ _ => dsimp [theta] at h; omega
      | portX pv => cases pv <;> (dsimp [theta] at h; omega)
      | highY qv => cases qv <;> (dsimp [theta] at h; omega)
    | second i =>
      cases v with
      | bot | baseP | top => exact False.elim (hv trivial)
      | priv ev =>
        cases ev with
        | second j => dsimp [theta] at h; have := finEq (by omega : i.val = j.val); subst this; rfl
        | first _ => dsimp [theta] at h; omega
      | repX _ _ | repY _ _ => dsimp [theta] at h; omega
      | portX pv => cases pv <;> (dsimp [theta] at h; omega)
      | highY qv => cases qv <;> (dsimp [theta] at h; omega)
  | highY qu =>
    cases qu with
    | base i =>
      cases v with
      | bot | baseP | top => exact False.elim (hv trivial)
      | highY qv =>
        cases qv with
        | base j => dsimp [theta] at h; have := finEq (by omega : i.val = j.val); subst this; rfl
        | extra _ _ => dsimp [theta] at h; omega
      | repX _ _ | repY _ _ => dsimp [theta] at h; omega
      | portX pv => cases pv <;> (dsimp [theta] at h; omega)
      | priv ev => cases ev <;> (dsimp [theta] at h; omega)
    | extra i hi =>
      cases v with
      | bot | baseP | top => exact False.elim (hv trivial)
      | highY qv =>
        cases qv with
        | extra j _ => dsimp [theta] at h; have := finEq (by omega : i.val = j.val); subst this; rfl
        | base _ => dsimp [theta] at h; omega
      | repX _ _ | repY _ _ => dsimp [theta] at h; omega
      | portX pv => cases pv <;> (dsimp [theta] at h; omega)
      | priv ev => cases ev <;> (dsimp [theta] at h; omega)
  | repY i hi =>
    cases v with
    | bot | baseP | top => exact False.elim (hv trivial)
    | repY j _ => dsimp [theta] at h; have := finEq (by omega : i.val = j.val); subst this; rfl
    | repX _ _ => dsimp [theta] at h; omega
    | portX pv => cases pv <;> (dsimp [theta] at h; omega)
    | priv ev => cases ev <;> (dsimp [theta] at h; omega)
    | highY qv => cases qv <;> (dsimp [theta] at h; omega)

private theorem theta_upper_gamma {k : Nat} (hk : 0 < k) {sx sy : Fin k → Bool}
    {w : Code k sx sy} (hw : inGamma w) : theta w ≤ 12 * k - 2 := by
  cases w with
  | bot | baseP | top => exact False.elim (hw trivial)
  | portX p => cases p with | base i | extra i _ => have := i.isLt; dsimp [theta]; omega
  | repX i _ | repY i _ => have := i.isLt; dsimp [theta]; omega
  | priv e => cases e with | first i | second i => have := i.isLt; dsimp [theta]; omega
  | highY q => cases q with | base i | extra i _ => have := i.isLt; dsimp [theta]; omega

private theorem theta_not_slot {k : Nat} {sx sy : Fin k → Bool}
    {w : Code k sx sy} (hw : inGamma w) (m : Nat) :
    theta w ≠ 12 * m + 3 ∧ theta w ≠ 12 * m + 5 ∧
      theta w ≠ 12 * m + 9 ∧ theta w ≠ 12 * m + 11 := by
  cases w with
  | bot | baseP | top => exact False.elim (hw trivial)
  | portX p => cases p <;> (dsimp [theta]; omega)
  | repX _ _ | repY _ _ => dsimp [theta]; omega
  | priv e => cases e <;> (dsimp [theta]; omega)
  | highY q => cases q <;> (dsimp [theta]; omega)

private theorem theta_no_sx {k : Nat} {sx sy : Fin k → Bool}
    {j : Fin k} (hnsx : ¬sx j = true) {w : Code k sx sy} (hw : inGamma w) :
    theta w ≠ 12 * j.val ∧ theta w ≠ 12 * j.val + 1 := by
  have finEq : ∀ {a b : Fin k}, a.val = b.val → a = b := fun hab => Fin.ext hab
  cases w with
  | bot | baseP | top => exact False.elim (hw trivial)
  | portX p =>
    cases p with
    | extra i hi =>
      refine ⟨fun h => ?_, by dsimp [theta]; omega⟩
      dsimp [theta] at h
      have hij := finEq (by omega : i.val = j.val)
      subst hij; exact hnsx hi
    | base _ => dsimp [theta]; omega
  | repX i hi =>
    refine ⟨by dsimp [theta]; omega, fun h => ?_⟩
    dsimp [theta] at h
    have hij := finEq (by omega : i.val = j.val)
    subst hij; exact hnsx hi
  | repY _ _ => dsimp [theta]; omega
  | priv e => cases e <;> (dsimp [theta]; omega)
  | highY q => cases q <;> (dsimp [theta]; omega)

private theorem theta_no_sy {k : Nat} {sx sy : Fin k → Bool}
    {j : Fin k} (hnsy : ¬sy j = true) {w : Code k sx sy} (hw : inGamma w) :
    theta w ≠ 12 * j.val + 7 ∧ theta w ≠ 12 * j.val + 8 := by
  have finEq : ∀ {a b : Fin k}, a.val = b.val → a = b := fun hab => Fin.ext hab
  cases w with
  | bot | baseP | top => exact False.elim (hw trivial)
  | repY i hi =>
    refine ⟨fun h => ?_, by dsimp [theta]; omega⟩
    dsimp [theta] at h
    have hij := finEq (by omega : i.val = j.val)
    subst hij; exact hnsy hi
  | highY q =>
    cases q with
    | extra i hi =>
      refine ⟨by dsimp [theta]; omega, fun h => ?_⟩
      dsimp [theta] at h
      have hij := finEq (by omega : i.val = j.val)
      subst hij; exact hnsy hi
    | base _ => dsimp [theta]; omega
  | repX _ _ => dsimp [theta]; omega
  | portX p => cases p <;> (dsimp [theta]; omega)
  | priv e => cases e <;> (dsimp [theta]; omega)

private theorem gamma_cover_step {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    {u v : Code k sx sy} (hu : inGamma u) (hv : inGamma v)
    (hc : codeCover hk sx sy u v) :
    (∀ w : Code k sx sy, inGamma w →
      ¬(min (theta u) (theta v) < theta w ∧ theta w < max (theta u) (theta v))) ∨
    (∀ w : Code k sx sy, inGamma w →
      min (theta u) (theta v) ≤ theta w ∧ theta w ≤ max (theta u) (theta v)) := by
  cases u with
  | bot | baseP | top => exact False.elim (hu trivial)
  | repX _ _ | highY _ =>
    cases v <;> first | exact False.elim (hv trivial) | exact False.elim hc
  | portX p =>
    cases v with
    | bot | baseP | top => exact False.elim (hv trivial)
    | portX _ | repY _ _ | highY _ => exact False.elim hc
    | repX x hx =>
      dsimp [codeCover] at hc; subst hc
      refine .inl fun w _ => ?_
      generalize theta w = t
      cases p <;> (dsimp [Port.vertex, theta]; omega)
    | priv e =>
      dsimp [codeCover] at hc; subst hc
      cases e with
      | first i =>
        refine .inl fun w hw => ?_
        have hrem := theta_not_slot hw i.val
        generalize theta w = t at hrem ⊢
        dsimp [portX, theta]; omega
      | second i =>
        have hi_lt := i.isLt
        by_cases hwrap : i.val + 1 = k
        · right
          intro w hw
          have hup := theta_upper_gamma hk hw
          have hsucc_val : (succMod hk i).val = 0 := by
            dsimp [succMod]; rw [hwrap, Nat.mod_self]
          dsimp [portX]
          split
          · generalize theta w = t at hup ⊢
            dsimp [theta]; omega
          · next hnsx =>
            have hno := theta_no_sx hnsx hw
            generalize theta w = t at hup hno ⊢
            dsimp [theta]; omega
        · left
          intro w hw
          have hrem := theta_not_slot hw i.val
          have hsucc_val : (succMod hk i).val = i.val + 1 := by
            dsimp [succMod]; exact Nat.mod_eq_of_lt (by omega)
          dsimp [portX]
          split
          · generalize theta w = t at hrem ⊢
            dsimp [theta]; omega
          · next hnsx =>
            have hno := theta_no_sx hnsx hw
            generalize theta w = t at hrem hno ⊢
            dsimp [theta]; omega
  | repY y hy =>
    cases v with
    | bot | baseP | top => exact False.elim (hv trivial)
    | portX _ | repX _ _ | repY _ _ | priv _ => exact False.elim hc
    | highY q =>
      dsimp [codeCover] at hc; subst hc
      refine .inl fun w _ => ?_
      generalize theta w = t
      cases q <;> (dsimp [Port.vertex, theta]; omega)
  | priv e =>
    cases v with
    | bot | baseP | top => exact False.elim (hv trivial)
    | portX _ | repX _ _ | repY _ _ | priv _ => exact False.elim hc
    | highY q =>
      dsimp [codeCover] at hc; subst hc
      refine .inl fun w hw => ?_
      cases e with
      | first i =>
        have hrem := theta_not_slot hw i.val
        generalize theta w = t at hrem ⊢
        dsimp [portY, theta]; omega
      | second i =>
        have hrem := theta_not_slot hw i.val
        dsimp [portY]
        split
        · generalize theta w = t at hrem ⊢
          dsimp [theta]; omega
        · next hnsy =>
          have hno := theta_no_sy hnsy hw
          generalize theta w = t at hrem hno ⊢
          dsimp [theta]; omega

private theorem gamma_edge_step {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    {u v : Code k sx sy} (hu : inGamma u) (hv : inGamma v)
    (he : codeEdge hk sx sy u v) :
    (∀ w : Code k sx sy, inGamma w →
      ¬(min (theta u) (theta v) < theta w ∧ theta w < max (theta u) (theta v))) ∨
    (∀ w : Code k sx sy, inGamma w →
      min (theta u) (theta v) ≤ theta w ∧ theta w ≤ max (theta u) (theta v)) := by
  rcases he with hc | hc
  · exact gamma_cover_step hk sx sy hu hv hc
  · have h := gamma_cover_step hk sx sy hv hu hc
    have hmin : min (theta v) (theta u) = min (theta u) (theta v) := Nat.min_comm _ _
    have hmax : max (theta v) (theta u) = max (theta u) (theta v) := Nat.max_comm _ _
    rw [hmin, hmax] at h
    exact h

/-- Given an X-side vertex `wX` and a Y-side vertex `wY` that separate `s, t ∈ Γ` on opposite
open arcs, construct a `P`-chain `Cut` separating `s` and `t`. -/
private theorem arc_hasPChainCut {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    {s t wX wY : Code k sx sy}
    (hs : inGamma s) (ht : inGamma t)
    (hX : isXSide wX) (hY : isYSide wY)
    (hsep :
      let t1 := min (theta wX) (theta wY)
      let t2 := max (theta wX) (theta wY)
      ((t1 < theta s ∧ theta s < t2) ∧ (theta t < t1 ∨ t2 < theta t)) ∨
      ((theta s < t1 ∨ t2 < theta s) ∧ (t1 < theta t ∧ theta t < t2))) :
    HasPChainCut (by omega) sx sy s t := by
  let hk : 0 < k := by omega
  let z0 : Fin k := ⟨0, hk⟩
  have hwX_gamma : inGamma wX := by cases wX <;> first | exact False.elim hX | exact fun h => False.elim h
  have hwY_gamma : inGamma wY := by cases wY <;> first | exact False.elim hY | exact fun h => False.elim h
  have half : ∀ {s' t' : Code k sx sy}, inGamma s' → inGamma t' →
      min (theta wX) (theta wY) < theta s' → theta s' < max (theta wX) (theta wY) →
      (theta t' < min (theta wX) (theta wY) ∨ max (theta wX) (theta wY) < theta t') →
      HasPChainCut hk sx sy s' t' := by
    intro s' t' hs' ht' hs1 hs2 ht_out
    let t1 := min (theta wX) (theta wY)
    let t2 := max (theta wX) (theta wY)
    have ht12 : t1 < t2 := by omega
    let p := pickPortX wX z0
    let q := pickPortY wY z0
    let L (u : Code k sx sy) : Prop := isHub u ∨ (t1 ≤ theta u ∧ theta u ≤ t2)
    let R (u : Code k sx sy) : Prop := isHub u ∨ (theta u ≤ t1 ∨ t2 ≤ theta u)
    have memChain : ∀ u, L u → R u → PChain p q u ∧ u ≠ s' ∧ u ≠ t' := by
      intro u lu ru
      by_cases hhub : isHub u
      · refine ⟨?_, fun heq => hs' (heq ▸ hhub), fun heq => ht' (heq ▸ hhub)⟩
        cases u <;> first | exact False.elim hhub | trivial
      · have hug : inGamma u := hhub
        have hlu : t1 ≤ theta u ∧ theta u ≤ t2 := lu.resolve_left hhub
        have hru : theta u ≤ t1 ∨ t2 ≤ theta u := ru.resolve_left hhub
        have hteq : theta u = theta wX ∨ theta u = theta wY := by
          dsimp [t1, t2] at hlu hru ht12
          omega
        have hueq : u = wX ∨ u = wY := by
          rcases hteq with h1 | h2
          · exact .inl (theta_inj_gamma hug hwX_gamma h1)
          · exact .inr (theta_inj_gamma hug hwY_gamma h2)
        rcases hueq with rfl | rfl
        · refine ⟨mem_pChain_pickX hX z0 q, ?_, ?_⟩
          · intro h; subst h; omega
          · intro h; subst h; omega
        · refine ⟨mem_pChain_pickY hY p z0, ?_, ?_⟩
          · intro h; subst h; omega
          · intro h; subst h; omega
    refine ⟨p, q,
      { left := L
        right := R
        start := ⟨.inr ⟨by omega, by omega⟩, fun hr => by
          rcases hr with hh | hr'
          · exact hs' hh
          · omega⟩
        finish := ⟨.inr (by omega), fun hl => by
          rcases hl with hh | hl'
          · exact ht' hh
          · omega⟩
        cover := fun a b hab => by
          by_cases ha : isHub a
          · by_cases hb : isHub b
            · exact .inl ⟨.inl ha, .inl hb⟩
            · by_cases hbin : t1 ≤ theta b ∧ theta b ≤ t2
              · exact .inl ⟨.inl ha, .inr hbin⟩
              · exact .inr ⟨.inl ha, .inr (by omega)⟩
          · by_cases hb : isHub b
            · by_cases hain : t1 ≤ theta a ∧ theta a ≤ t2
              · exact .inl ⟨.inr hain, .inl hb⟩
              · exact .inr ⟨.inr (by omega), .inl hb⟩
            · rcases gamma_edge_step hk sx sy ha hb hab with hnw | hwr
              · have h1 := hnw wX hwX_gamma
                have h2 := hnw wY hwY_gamma
                by_cases hain : t1 ≤ theta a ∧ theta a ≤ t2
                · by_cases hbin : t1 ≤ theta b ∧ theta b ≤ t2
                  · exact .inl ⟨.inr hain, .inr hbin⟩
                  · refine .inr ⟨.inr ?_, .inr (by omega)⟩
                    dsimp [t1, t2] at hain hbin ht12 ⊢
                    omega
                · refine .inr ⟨.inr (by omega), .inr ?_⟩
                  dsimp [t1, t2] at hain ht12 ⊢
                  omega
              · have h1 := hwr wX hwX_gamma
                have h2 := hwr wY hwY_gamma
                refine .inr ⟨.inr ?_, .inr ?_⟩ <;>
                  (dsimp [t1, t2] at ht12 ⊢; omega)
        chain := fun a b la ra lb rb =>
          pChain_comp hk sx sy p q (memChain a la ra).1 (memChain b lb rb).1
      }, memChain⟩
  rcases hsep with ⟨⟨hs1, hs2⟩, ht_out⟩ | ⟨hs_out, ⟨ht1, ht2⟩⟩
  · exact half hs ht hs1 hs2 ht_out
  · exact hasPChainCut_symm (half ht hs ht1 ht2 hs_out)

private def xVert {k : Nat} {sx sy : Fin k → Bool} : Code k sx sy → Fin k → Fin k
  | .portX p, _ => p.vertex
  | .repX x _, _ => x
  | _, d => d

private def yVert {k : Nat} {sx sy : Fin k → Bool} : Code k sx sy → Fin k → Fin k
  | .highY q, _ => q.vertex
  | .repY y _, _ => y
  | _, d => d

private theorem theta_xSide_bounds {k : Nat} {sx sy : Fin k → Bool}
    {u : Code k sx sy} (hu : isXSide u) (d : Fin k) :
    12 * (xVert u d).val ≤ theta u ∧ theta u ≤ 12 * (xVert u d).val + 2 := by
  cases u with
  | portX p => cases p <;> dsimp [xVert, Port.vertex, theta] <;> omega
  | repX x _ => dsimp [xVert, theta]; omega
  | _ => exact False.elim hu

private theorem theta_ySide_bounds {k : Nat} {sx sy : Fin k → Bool}
    {u : Code k sx sy} (hu : isYSide u) (d : Fin k) :
    12 * (yVert u d).val + 6 ≤ theta u ∧ theta u ≤ 12 * (yVert u d).val + 8 := by
  cases u with
  | highY q => cases q <;> dsimp [yVert, Port.vertex, theta] <;> omega
  | repY y _ => dsimp [yVert, theta]; omega
  | _ => exact False.elim hu

/-- Master sufficiency lemma: if there are at least 3 distinct X-side vertices and at least 3
distinct Y-side vertices, EVERY incomparable pair has a maximal `P`-chain `Cut` separator. -/
theorem hasPChainCut_of_three_sides {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (hX3 : ∃ u1 u2 u3 : Code k sx sy,
      isXSide u1 ∧ isXSide u2 ∧ isXSide u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3)
    (hY3 : ∃ v1 v2 v3 : Code k sx sy,
      isYSide v1 ∧ isYSide v2 ∧ isYSide v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3)
    {s t : Code k sx sy} (hinc : ¬codeComp (by omega) sx sy s t) :
    HasPChainCut (by omega) sx sy s t := by
  let hk : 0 < k := by omega
  let z0 : Fin k := ⟨0, hk⟩
  -- Eliminate `.bot`, `.top`, `.priv`, and `.baseP` first:
  cases hs_case : s with
  | bot => exact False.elim (hinc (.inl (hs_case ▸ trivial)))
  | top => exact False.elim (hinc (.inr (hs_case ▸ codeLe_top hk sx sy t)))
  | priv e =>
    exact hasPChainCut_symm (priv_hasPChainCut hk sx sy t e (fun hc =>
      hinc (hs_case ▸ codeComp_symm hc)))
  | baseP =>
    cases ht_case : t with
    | priv e => exact priv_hasPChainCut hk sx sy .baseP e (hs_case ▸ ht_case ▸ hinc)
    | bot | portX _ | repX _ _ =>
      exact False.elim (hinc (.inr (by rw [hs_case, ht_case]; trivial)))
    | baseP | repY _ _ | highY _ | top =>
      exact False.elim (hinc (.inl (by rw [hs_case, ht_case]; trivial)))
  | portX _ | repX _ _ =>
    rw [← hs_case]
    have hsX : isXSide s := by rw [hs_case]; trivial
    cases ht_case : t with
    | bot => exact False.elim (hinc (.inr (ht_case ▸ trivial)))
    | priv e => exact priv_hasPChainCut hk sx sy s e (ht_case ▸ hinc)
    | baseP | repY _ _ | highY _ | top =>
      exact False.elim (hinc (.inl (by rw [hs_case, ht_case]; trivial)))
    | portX _ | repX _ _ =>
      rw [← ht_case]
      have htX : isXSide t := by rw [ht_case]; trivial
      -- Both `s` and `t` are X-side vertices!
      have halfXX : ∀ {a b : Code k sx sy}, isXSide a → isXSide b →
          ¬codeComp hk sx sy a b → theta a < theta b → HasPChainCut hk sx sy a b := by
        intro a b haX hbX hab hlt
        have hag : inGamma a := by cases a <;> first | exact False.elim haX | exact fun h => False.elim h
        have hbg : inGamma b := by cases b <;> first | exact False.elim hbX | exact fun h => False.elim h
        let ia := xVert a z0
        let ib := xVert b z0
        have hba_bounds := theta_xSide_bounds haX z0
        have hbb_bounds := theta_xSide_bounds hbX z0
        have hiab : ia.val ≤ ib.val := by dsimp [ia, ib] at *; omega
        by_cases heq_i : ia.val = ib.val
        · have hia_eq : ia = ib := Fin.ext heq_i
          -- Same X-vertex: since `a, b` are incomparable and `theta a < theta b`,
          -- `a = .portX (.extra ia hia)` (`12*ia`) and `b = .portX (.base ia)` (`12*ia + 2`).
          have hex : ∃ hia : sx ia = true, theta a = 12 * ia.val ∧ theta b = 12 * ia.val + 2 := by
            cases a with
            | repX xa hxa =>
              cases b with
              | portX pb =>
                have hv : pb.vertex = xa := by dsimp [ia, ib, xVert] at hia_eq; exact hia_eq.symm
                exact False.elim (hab (.inr hv))
              | repX xb _ =>
                have hv : xa = xb := by dsimp [ia, ib, xVert] at hia_eq; exact hia_eq
                exact False.elim (hab (.inl hv))
              | _ => exact False.elim hbX
            | portX pa =>
              cases b with
              | repX xb _ =>
                have hv : pa.vertex = xb := by dsimp [ia, ib, xVert] at hia_eq; exact hia_eq
                exact False.elim (hab (.inl hv))
              | portX pb =>
                cases pa with
                | base xa =>
                  cases pb with
                  | base xb =>
                    have hv : xa = xb := by dsimp [ia, ib, xVert, Port.vertex] at hia_eq; exact hia_eq
                    subst hv; exact False.elim (hab (.inl rfl))
                  | extra xb _ =>
                    have hv : xa = xb := by dsimp [ia, ib, xVert, Port.vertex] at hia_eq; exact hia_eq
                    subst hv; dsimp [theta] at hlt; omega
                | extra xa hxa =>
                  cases pb with
                  | extra xb _ =>
                    have hv : xa = xb := by dsimp [ia, ib, xVert, Port.vertex] at hia_eq; exact hia_eq
                    subst hv; exact False.elim (hab (.inl rfl))
                  | base xb =>
                    have hv : xa = xb := by dsimp [ia, ib, xVert, Port.vertex] at hia_eq; exact hia_eq
                    subst hv; exact ⟨hxa, rfl, rfl⟩
              | _ => exact False.elim hbX
            | _ => exact False.elim haX
          obtain ⟨hia, hta_val, htb_val⟩ := hex
          let wX : Code k sx sy := .repX ia hia
          let wY : Code k sx sy := .highY (.base ia)
          apply arc_hasPChainCut hk2 sx sy hag hbg (wX := wX) (wY := wY) trivial trivial
          dsimp only
          rw [hta_val, htb_val]
          dsimp [wX, wY, theta]
          omega
        · -- `ia.val < ib.val`! Pick `wX ∈ {u1, u2, u3} \ {a, b}` and pair with `.highY (.base ib)` or `.highY (.base ia)`.
          obtain ⟨u1, u2, u3, hu1, hu2, hu3, h12, h13, h23⟩ := hX3
          have hexX : ∃ wX, isXSide wX ∧ wX ≠ a ∧ wX ≠ b := by
            by_cases h1a : u1 = a
            · by_cases h2b : u2 = b
              · exact ⟨u3, hu3, h1a ▸ h13.symm, h2b ▸ h23.symm⟩
              · exact ⟨u2, hu2, h1a ▸ h12.symm, h2b⟩
            · by_cases h1b : u1 = b
              · by_cases h2a : u2 = a
                · exact ⟨u3, hu3, h2a ▸ h23.symm, h1b ▸ h13.symm⟩
                · exact ⟨u2, hu2, h2a, h1b ▸ h12.symm⟩
              · exact ⟨u1, hu1, h1a, h1b⟩
          obtain ⟨wX, hwX, hwa, hwb⟩ := hexX
          have hwXg : inGamma wX := by cases wX <;> first | exact False.elim hwX | exact fun h => False.elim h
          have htwa : theta wX ≠ theta a := fun h => hwa (theta_inj_gamma hwXg hag h)
          have htwb : theta wX ≠ theta b := fun h => hwb (theta_inj_gamma hwXg hbg h)
          by_cases hinside : theta a < theta wX ∧ theta wX < theta b
          · let wY : Code k sx sy := .highY (.base ib)
            apply arc_hasPChainCut hk2 sx sy hag hbg hwX (wY := wY) trivial
            dsimp [wY, theta, ia, ib] at hba_bounds hbb_bounds heq_i hiab hinside ⊢
            omega
          · let wY : Code k sx sy := .highY (.base ia)
            apply arc_hasPChainCut hk2 sx sy hag hbg hwX (wY := wY) trivial
            dsimp [wY, theta, ia, ib] at hba_bounds hbb_bounds heq_i hiab hinside htwa htwb hlt ⊢
            omega
      have hsag : inGamma s := by rw [hs_case] <;> exact fun h => False.elim h
      have htbg : inGamma t := by rw [ht_case] <;> exact fun h => False.elim h
      have hne_st : theta s ≠ theta t := fun h =>
        hinc (.inl (theta_inj_gamma hsag htbg h ▸ codeLe_refl hk2 sx sy s))
      rcases Nat.lt_or_gt_of_ne hne_st with hlt | hgt
      · exact halfXX hsX htX hinc hlt
      · exact hasPChainCut_symm (halfXX htX hsX (fun hc => hinc (codeComp_symm hc)) hgt)
  | repY _ _ | highY _ =>
    rw [← hs_case]
    have hsY : isYSide s := by rw [hs_case]; trivial
    cases ht_case : t with
    | top => exact False.elim (hinc (.inl (ht_case ▸ codeLe_top hk sx sy s)))
    | priv e => exact priv_hasPChainCut hk sx sy s e (ht_case ▸ hinc)
    | bot | portX _ | repX _ _ | baseP =>
      exact False.elim (hinc (.inr (by rw [hs_case, ht_case]; trivial)))
    | repY _ _ | highY _ =>
      rw [← ht_case]
      have htY : isYSide t := by rw [ht_case]; trivial
      -- Both `s` and `t` are Y-side vertices!
      have halfYY : ∀ {a b : Code k sx sy}, isYSide a → isYSide b →
          ¬codeComp hk sx sy a b → theta a < theta b → HasPChainCut hk sx sy a b := by
        intro a b haY hbY hab hlt
        have hag : inGamma a := by cases a <;> first | exact False.elim haY | exact fun h => False.elim h
        have hbg : inGamma b := by cases b <;> first | exact False.elim hbY | exact fun h => False.elim h
        let ia := yVert a z0
        let ib := yVert b z0
        have hba_bounds := theta_ySide_bounds haY z0
        have hbb_bounds := theta_ySide_bounds hbY z0
        have hiab : ia.val ≤ ib.val := by dsimp [ia, ib] at *; omega
        by_cases heq_i : ia.val = ib.val
        · have hia_eq : ia = ib := Fin.ext heq_i
          have hex : ∃ hia : sy ia = true, theta a = 12 * ia.val + 6 ∧ theta b = 12 * ia.val + 8 := by
            cases a with
            | repY ya hya =>
              cases b with
              | highY qb =>
                have hv : qb.vertex = ya := by dsimp [ia, ib, yVert] at hia_eq; exact hia_eq.symm
                exact False.elim (hab (.inl hv))
              | repY yb _ =>
                have hv : ya = yb := by dsimp [ia, ib, yVert] at hia_eq; exact hia_eq
                exact False.elim (hab (.inl hv))
              | _ => exact False.elim hbY
            | highY qa =>
              cases b with
              | repY yb _ =>
                have hv : qa.vertex = yb := by dsimp [ia, ib, yVert] at hia_eq; exact hia_eq
                exact False.elim (hab (.inr hv))
              | highY qb =>
                cases qa with
                | extra ya _ =>
                  cases qb with
                  | extra yb _ =>
                    have hv : ya = yb := by dsimp [ia, ib, yVert, Port.vertex] at hia_eq; exact hia_eq
                    subst hv; exact False.elim (hab (.inl rfl))
                  | base yb =>
                    have hv : ya = yb := by dsimp [ia, ib, yVert, Port.vertex] at hia_eq; exact hia_eq
                    subst hv; dsimp [theta] at hlt; omega
                | base ya =>
                  cases qb with
                  | base yb =>
                    have hv : ya = yb := by dsimp [ia, ib, yVert, Port.vertex] at hia_eq; exact hia_eq
                    subst hv; exact False.elim (hab (.inl rfl))
                  | extra yb hyb =>
                    have hv : ya = yb := by dsimp [ia, ib, yVert, Port.vertex] at hia_eq; exact hia_eq
                    subst hv; exact ⟨hyb, rfl, rfl⟩
              | _ => exact False.elim hbY
            | _ => exact False.elim haY
          obtain ⟨hia, hta_val, htb_val⟩ := hex
          let wX : Code k sx sy := .portX (.base ia)
          let wY : Code k sx sy := .repY ia hia
          apply arc_hasPChainCut hk2 sx sy hag hbg (wX := wX) (wY := wY) trivial trivial
          dsimp only
          rw [hta_val, htb_val]
          dsimp [wX, wY, theta]
          omega
        · obtain ⟨v1, v2, v3, hv1, hv2, hv3, h12, h13, h23⟩ := hY3
          have hexY : ∃ wY, isYSide wY ∧ wY ≠ a ∧ wY ≠ b := by
            by_cases h1a : v1 = a
            · by_cases h2b : v2 = b
              · exact ⟨v3, hv3, h1a ▸ h13.symm, h2b ▸ h23.symm⟩
              · exact ⟨v2, hv2, h1a ▸ h12.symm, h2b⟩
            · by_cases h1b : v1 = b
              · by_cases h2a : v2 = a
                · exact ⟨v3, hv3, h2a ▸ h23.symm, h1b ▸ h13.symm⟩
                · exact ⟨v2, hv2, h2a, h1b ▸ h12.symm⟩
              · exact ⟨v1, hv1, h1a, h1b⟩
          obtain ⟨wY, hwY, hwa, hwb⟩ := hexY
          have hwYg : inGamma wY := by cases wY <;> first | exact False.elim hwY | exact fun h => False.elim h
          have htwa : theta wY ≠ theta a := fun h => hwa (theta_inj_gamma hwYg hag h)
          have htwb : theta wY ≠ theta b := fun h => hwb (theta_inj_gamma hwYg hbg h)
          by_cases hinside : theta a < theta wY ∧ theta wY < theta b
          · let wX : Code k sx sy := .portX (.base ia)
            apply arc_hasPChainCut hk2 sx sy hag hbg (wX := wX) trivial hwY
            dsimp [wX, theta, ia, ib] at hba_bounds hbb_bounds heq_i hiab hinside ⊢
            omega
          · let wX : Code k sx sy := .portX (.base ib)
            apply arc_hasPChainCut hk2 sx sy hag hbg (wX := wX) trivial hwY
            dsimp [wX, theta, ia, ib] at hba_bounds hbb_bounds heq_i hiab hinside htwa htwb hlt ⊢
            omega
      have hsag : inGamma s := by rw [hs_case] <;> exact fun h => False.elim h
      have htbg : inGamma t := by rw [ht_case] <;> exact fun h => False.elim h
      have hne_st : theta s ≠ theta t := fun h =>
        hinc (.inl (theta_inj_gamma hsag htbg h ▸ codeLe_refl hk2 sx sy s))
      rcases Nat.lt_or_gt_of_ne hne_st with hlt | hgt
      · exact halfYY hsY htY hinc hlt
      · exact hasPChainCut_symm (halfYY htY hsY (fun hc => hinc (codeComp_symm hc)) hgt)

/-- All-size theorem (`k ≥ 3`): EVERY split pattern on `C_{2k}` has a maximal `P`-chain `Cut`
separator for every incomparable pair of intents. -/
theorem codeSeparator_of_three_le {k : Nat} (hk3 : 3 ≤ k) (sx sy : Fin k → Bool)
    {s t : Code k sx sy} (hinc : ¬codeComp (by omega) sx sy s t) :
    HasPChainCut (by omega) sx sy s t := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  apply hasPChainCut_of_three_sides (by omega) sx sy _ _ hinc
  · refine ⟨.portX (.base i0), .portX (.base i1), .portX (.base i2), trivial, trivial, trivial, ?_, ?_, ?_⟩
    · intro h; injection h with hp; injection hp with hi; exact h01 hi
    · intro h; injection h with hp; injection hp with hi; exact h02 hi
    · intro h; injection h with hp; injection hp with hi; exact h12 hi
  · refine ⟨.highY (.base i0), .highY (.base i1), .highY (.base i2), trivial, trivial, trivial, ?_, ?_, ?_⟩
    · intro h; injection h with hp; injection hp with hi; exact h01 hi
    · intro h; injection h with hp; injection hp with hi; exact h02 hi
    · intro h; injection h with hp; injection hp with hi; exact h12 hi

private def onArcY {sx sy : Fin 2 → Bool} (target : Fin 2) : Code 2 sx sy → Prop
  | .priv (.first y) => y = target
  | .priv (.second y) => y = target
  | .repY y _ => y = target
  | .highY q => q.vertex = target
  | _ => False

private theorem onArcY_incomp {sx sy : Fin 2 → Bool} {u v : Code 2 sx sy}
    (hu : onArcY ⟨0, by decide⟩ u) (hv : onArcY ⟨1, by decide⟩ v) :
    ¬codeComp (by decide) sx sy u v := by
  have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
  have portY_vert : ∀ e : Edge 2, (portY sy e).vertex = match e with | .first y | .second y => y := by
    rintro (y | y)
    · rfl
    · dsimp [portY]; split <;> rfl
  cases u with
  | bot | portX _ | repX _ _ | baseP | top => exact False.elim hu
  | repY yu _ =>
    dsimp [onArcY] at hu; subst hu
    cases v with
    | bot | portX _ | repX _ _ | baseP | top => exact False.elim hv
    | repY yv _ => dsimp [onArcY] at hv; subst hv; rintro (h | h); exact hne h; exact hne h.symm
    | highY qv => dsimp [onArcY] at hv; rintro (h | h); (dsimp [codeLe] at h; exact hne (h.symm.trans hv)); exact False.elim h
    | priv _ => rintro (h | h) <;> exact False.elim h
  | highY qu =>
    dsimp [onArcY] at hu
    cases v with
    | bot | portX _ | repX _ _ | baseP | top => exact False.elim hv
    | repY yv _ => dsimp [onArcY] at hv; subst hv; rintro (h | h); exact False.elim h; (dsimp [codeLe] at h; exact hne (hu.symm.trans h))
    | highY qv =>
      dsimp [onArcY] at hv
      rintro (h | h) <;> (subst h; exact hne (hu.symm.trans hv))
    | priv ev =>
      rcases ev with yv | yv <;> (
        dsimp [onArcY] at hv; subst hv
        rintro (h | h)
        · exact False.elim h
        · have hveq := congrArg Port.vertex h
          rw [portY_vert] at hveq
          dsimp at hveq
          exact hne (hu.symm.trans hveq.symm))
  | priv eu =>
    rcases eu with yu | yu <;> (
      dsimp [onArcY] at hu; subst hu
      cases v with
      | bot | portX _ | repX _ _ | baseP | top => exact False.elim hv
      | repY _ _ => rintro (h | h) <;> exact False.elim h
      | highY qv =>
        dsimp [onArcY] at hv
        rintro (h | h)
        · have hveq := congrArg Port.vertex h
          rw [portY_vert] at hveq
          dsimp at hveq
          exact hne (hveq.trans hv)
        · exact False.elim h
      | priv ev =>
        rcases ev with yv | yv <;> (
          dsimp [onArcY] at hv; subst hv
          rintro (h | h) <;> cases h))

/-- On `C_4` (`k = 2`), if no vertex on shore `X` is split, the two incomparable `X`-port
intents `.portX (.base 0)` and `.portX (.base 1)` admit NO chain `Cut` at all. -/
theorem c4_noCut_of_noSplitX {sx sy : Fin 2 → Bool} (hsx : ∀ x : Fin 2, sx x = false) :
    let i0 : Fin 2 := ⟨0, by decide⟩
    let i1 : Fin 2 := ⟨1, by decide⟩
    let s : Code 2 sx sy := .portX (.base i0)
    let t : Code 2 sx sy := .portX (.base i1)
    ¬codeComp (by decide) sx sy s t ∧
      ∀ _ : Cut (codeEdge (by decide) sx sy) (codeComp (by decide) sx sy) s t, False := by
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  let s : Code 2 sx sy := .portX (.base i0)
  let t : Code 2 sx sy := .portX (.base i1)
  have hne : i0 ≠ i1 := by decide
  have hsucc0 : succMod (by decide) i0 = i1 := by decide
  have hsucc1 : succMod (by decide) i1 = i0 := by decide
  refine ⟨?_, fun c => ?_⟩
  · rintro (h | h) <;> (dsimp [s, t, codeLe] at h; injection h with hi; exact hne (by first | exact hi | exact hi.symm))
  · have hex0 : ∃ vs0, Path (codeEdge (by decide) sx sy) t s vs0 ∧ ∀ u ∈ vs0, onArcY i0 u := by
      by_cases hy0 : sy i0 = true
      · refine ⟨[.priv (.first i0), .highY (.base i0), .repY i0 hy0, .highY (.extra i0 hy0), .priv (.second i0)],
          ⟨.inl rfl, .inl rfl, .inr rfl, .inl rfl,
            .inr (by dsimp [codeCover, portY]; rw [dif_pos hy0]),
            .inr (by dsimp [t, codeCover, portX]; rw [hsucc0, dif_neg (by rw [hsx i1]; decide)])⟩, ?_⟩
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl
      · refine ⟨[.priv (.first i0), .highY (.base i0), .priv (.second i0)],
          ⟨.inl rfl, .inl rfl,
            .inr (by dsimp [codeCover, portY]; rw [dif_neg hy0]),
            .inr (by dsimp [t, codeCover, portX]; rw [hsucc0, dif_neg (by rw [hsx i1]; decide)])⟩, ?_⟩
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> rfl
    have hex1 : ∃ vs1, Path (codeEdge (by decide) sx sy) t s vs1 ∧ ∀ v ∈ vs1, onArcY i1 v := by
      by_cases hy1 : sy i1 = true
      · refine ⟨[.priv (.second i1), .highY (.extra i1 hy1), .repY i1 hy1, .highY (.base i1), .priv (.first i1)],
          ⟨.inl (by dsimp [s, codeCover, portX]; rw [hsucc1, dif_neg (by rw [hsx i0]; decide)]),
            .inl (by dsimp [codeCover, portY]; rw [dif_pos hy1]),
            .inr rfl, .inl rfl, .inr rfl, .inr rfl⟩, ?_⟩
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl
      · refine ⟨[.priv (.second i1), .highY (.base i1), .priv (.first i1)],
          ⟨.inl (by dsimp [s, codeCover, portX]; rw [hsucc1, dif_neg (by rw [hsx i0]; decide)]),
            .inl (by dsimp [codeCover, portY]; rw [dif_neg hy1]),
            .inr rfl, .inr rfl⟩, ?_⟩
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> rfl
    obtain ⟨vs0, p0, hm0⟩ := hex0
    obtain ⟨vs1, p1, hm1⟩ := hex1
    obtain ⟨u, hu_mem, lu, ru⟩ := crosses c p0
    obtain ⟨v, hv_mem, lv, rv⟩ := crosses c p1
    exact onArcY_incomp (hm0 u hu_mem) (hm1 v hv_mem) (c.chain u v lu ru lv rv)

private def onArcX0 {sx sy : Fin 2 → Bool} : Code 2 sx sy → Prop
  | .priv (.first y) => y = ⟨0, by decide⟩
  | .priv (.second y) => y = ⟨1, by decide⟩
  | .repX x _ => x = ⟨0, by decide⟩
  | .portX p => p.vertex = ⟨0, by decide⟩
  | _ => False

private def onArcX1 {sx sy : Fin 2 → Bool} : Code 2 sx sy → Prop
  | .priv (.first y) => y = ⟨1, by decide⟩
  | .priv (.second y) => y = ⟨0, by decide⟩
  | .repX x _ => x = ⟨1, by decide⟩
  | .portX p => p.vertex = ⟨1, by decide⟩
  | _ => False

private theorem portX_vert_arc0 {sx : Fin 2 → Bool} {e : Edge 2}
    (he : match e with | .first y => y = ⟨0, by decide⟩ | .second y => y = ⟨1, by decide⟩) :
    (portX (by decide) sx e).vertex = ⟨0, by decide⟩ := by
  rcases e with y | y <;> subst he
  · rfl
  · dsimp [portX]; split <;> dsimp [Port.vertex] <;> decide

private theorem portX_vert_arc1 {sx : Fin 2 → Bool} {e : Edge 2}
    (he : match e with | .first y => y = ⟨1, by decide⟩ | .second y => y = ⟨0, by decide⟩) :
    (portX (by decide) sx e).vertex = ⟨1, by decide⟩ := by
  rcases e with y | y <;> subst he
  · rfl
  · dsimp [portX]; split <;> dsimp [Port.vertex] <;> decide

private theorem onArcX_incomp {sx sy : Fin 2 → Bool} {u v : Code 2 sx sy}
    (hu : onArcX0 u) (hv : onArcX1 v) :
    ¬codeComp (by decide) sx sy u v := by
  have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
  cases u with
  | bot | baseP | repY _ _ | highY _ | top => exact False.elim hu
  | repX xu _ =>
    dsimp [onArcX0] at hu; subst hu
    cases v with
    | bot | baseP | repY _ _ | highY _ | top => exact False.elim hv
    | repX xv _ => dsimp [onArcX1] at hv; subst hv; rintro (h | h); exact hne h; exact hne h.symm
    | portX pv => dsimp [onArcX1] at hv; rintro (h | h); exact False.elim h; (dsimp [codeLe] at h; exact hne (h.symm.trans hv))
    | priv _ => rintro (h | h) <;> exact False.elim h
  | portX pu =>
    dsimp [onArcX0] at hu
    cases v with
    | bot | baseP | repY _ _ | highY _ | top => exact False.elim hv
    | repX xv _ => dsimp [onArcX1] at hv; subst hv; rintro (h | h); (dsimp [codeLe] at h; exact hne (hu.symm.trans h)); exact False.elim h
    | portX pv =>
      dsimp [onArcX1] at hv
      rintro (h | h) <;> (subst h; exact hne (hu.symm.trans hv))
    | priv ev =>
      have hv_vert : (portX (by decide) sx ev).vertex = ⟨1, by decide⟩ :=
        portX_vert_arc1 (by cases ev <;> exact hv)
      rintro (h | h)
      · have hveq := congrArg Port.vertex h
        exact hne (hu.symm.trans (hveq.trans hv_vert))
      · exact False.elim h
  | priv eu =>
    have hu_vert : (portX (by decide) sx eu).vertex = ⟨0, by decide⟩ :=
      portX_vert_arc0 (by cases eu <;> exact hu)
    cases v with
    | bot | baseP | repY _ _ | highY _ | top => exact False.elim hv
    | repX _ _ => rintro (h | h) <;> exact False.elim h
    | portX pv =>
      dsimp [onArcX1] at hv
      rintro (h | h)
      · exact False.elim h
      · have hveq := congrArg Port.vertex h
        exact hne (hu_vert.symm.trans (hveq.symm.trans hv))
    | priv ev =>
      rcases eu with yu | yu <;> rcases ev with yv | yv <;> (
        dsimp [onArcX0, onArcX1] at hu hv
        subst hu; subst hv
        rintro (h | h) <;> cases h)

/-- On `C_4` (`k = 2`), if no vertex on shore `Y` is split, the two incomparable `Y`-port
intents `.highY (.base 0)` and `.highY (.base 1)` admit NO chain `Cut` at all. -/
theorem c4_noCut_of_noSplitY {sx sy : Fin 2 → Bool} (hsy : ∀ y : Fin 2, sy y = false) :
    let i0 : Fin 2 := ⟨0, by decide⟩
    let i1 : Fin 2 := ⟨1, by decide⟩
    let s : Code 2 sx sy := .highY (.base i0)
    let t : Code 2 sx sy := .highY (.base i1)
    ¬codeComp (by decide) sx sy s t ∧
      ∀ _ : Cut (codeEdge (by decide) sx sy) (codeComp (by decide) sx sy) s t, False := by
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  let s : Code 2 sx sy := .highY (.base i0)
  let t : Code 2 sx sy := .highY (.base i1)
  have hne : i0 ≠ i1 := by decide
  have hsucc0 : succMod (by decide) i0 = i1 := by decide
  have hsucc1 : succMod (by decide) i1 = i0 := by decide
  refine ⟨?_, fun c => ?_⟩
  · rintro (h | h) <;> (dsimp [s, t, codeLe] at h; injection h with hi; exact hne (by first | exact hi | exact hi.symm))
  · have hex0 : ∃ vs0, Path (codeEdge (by decide) sx sy) t s vs0 ∧ ∀ u ∈ vs0, onArcX0 u := by
      by_cases hx0 : sx i0 = true
      · refine ⟨[.priv (.first i0), .portX (.base i0), .repX i0 hx0, .portX (.extra i0 hx0), .priv (.second i1)],
          ⟨.inr rfl, .inr rfl, .inl rfl, .inr rfl,
            .inl (by dsimp [codeCover, portX]; rw [hsucc1, dif_pos hx0]),
            .inl (by dsimp [t, codeCover, portY]; rw [dif_neg (by rw [hsy i1]; decide)])⟩, ?_⟩
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl
      · refine ⟨[.priv (.first i0), .portX (.base i0), .priv (.second i1)],
          ⟨.inr rfl, .inr rfl,
            .inl (by dsimp [codeCover, portX]; rw [hsucc1, dif_neg hx0]),
            .inl (by dsimp [t, codeCover, portY]; rw [dif_neg (by rw [hsy i1]; decide)])⟩, ?_⟩
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> rfl
    have hex1 : ∃ vs1, Path (codeEdge (by decide) sx sy) t s vs1 ∧ ∀ v ∈ vs1, onArcX1 v := by
      by_cases hx1 : sx i1 = true
      · refine ⟨[.priv (.second i0), .portX (.extra i1 hx1), .repX i1 hx1, .portX (.base i1), .priv (.first i1)],
          ⟨.inr (by dsimp [s, codeCover, portY]; rw [dif_neg (by rw [hsy i0]; decide)]),
            .inr (by dsimp [codeCover, portX]; rw [hsucc0, dif_pos hx1]),
            .inl rfl, .inr rfl, .inl rfl, .inl rfl⟩, ?_⟩
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl
      · refine ⟨[.priv (.second i0), .portX (.base i1), .priv (.first i1)],
          ⟨.inr (by dsimp [s, codeCover, portY]; rw [dif_neg (by rw [hsy i0]; decide)]),
            .inr (by dsimp [codeCover, portX]; rw [hsucc0, dif_neg hx1]),
            .inl rfl, .inl rfl⟩, ?_⟩
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> rfl
    obtain ⟨vs0, p0, hm0⟩ := hex0
    obtain ⟨vs1, p1, hm1⟩ := hex1
    obtain ⟨u, hu_mem, lu, ru⟩ := crosses c p0
    obtain ⟨v, hv_mem, lv, rv⟩ := crosses c p1
    exact onArcX_incomp (hm0 u hu_mem) (hm1 v hv_mem) (c.chain u v lu ru lv rv)

/-- Exact `C_4` (`k = 2`) code-level boundary: every incomparable pair has a chain `Cut`
(and in fact a maximal `P`-chain `Cut`) iff both shores split at least one vertex. -/
theorem c4_codeSeparator_iff (sx sy : Fin 2 → Bool) :
    (∀ s t : Code 2 sx sy, ¬codeComp (by decide) sx sy s t →
      Nonempty (Cut (codeEdge (by decide) sx sy) (codeComp (by decide) sx sy) s t)) ↔
      (∃ x, sx x = true) ∧ (∃ y, sy y = true) := by
  constructor
  · intro hall
    by_cases hexX : ∃ x, sx x = true
    · refine ⟨hexX, ?_⟩
      by_cases hexY : ∃ y, sy y = true
      · exact hexY
      · have hsy : ∀ y : Fin 2, sy y = false := by
          intro y; cases h : sy y
          · rfl
          · exact False.elim (hexY ⟨y, h⟩)
        obtain ⟨hinc, hnocut⟩ := c4_noCut_of_noSplitY (sx := sx) hsy
        obtain ⟨c⟩ := hall _ _ hinc
        exact False.elim (hnocut c)
    · have hsx : ∀ x : Fin 2, sx x = false := by
        intro x; cases h : sx x
        · rfl
        · exact False.elim (hexX ⟨x, h⟩)
      obtain ⟨hinc, hnocut⟩ := c4_noCut_of_noSplitX (sy := sy) hsx
      obtain ⟨c⟩ := hall _ _ hinc
      exact False.elim (hnocut c)
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ s t hinc
    let i0 : Fin 2 := ⟨0, by decide⟩
    let i1 : Fin 2 := ⟨1, by decide⟩
    have h01 : i0 ≠ i1 := by decide
    have hpc : HasPChainCut (by decide) sx sy s t := by
      apply hasPChainCut_of_three_sides (by decide) sx sy _ _ hinc
      · refine ⟨.portX (.base i0), .portX (.base i1), .portX (.extra x hx), trivial, trivial, trivial, ?_, ?_, ?_⟩
        · intro h; injection h with hp; injection hp with hi; exact h01 hi
        · intro h; injection h with hp; cases hp
        · intro h; injection h with hp; cases hp
      · refine ⟨.highY (.base i0), .highY (.base i1), .highY (.extra y hy), trivial, trivial, trivial, ?_, ?_, ?_⟩
        · intro h; injection h with hp; injection hp with hi; exact h01 hi
        · intro h; injection h with hp; cases hp
        · intro h; injection h with hp; cases hp
    obtain ⟨_, _, c, _⟩ := hpc
    exact ⟨c⟩

/-- Exact `C_4` (`k = 2`) `P`-chain version: when both shores split at least one vertex,
every incomparable pair of codes admits a maximal `P`-chain `Cut`. -/
theorem c4_pChainCut_of_both_splits {sx sy : Fin 2 → Bool}
    (hx : ∃ x, sx x = true) (hy : ∃ y, sy y = true)
    {s t : Code 2 sx sy} (hinc : ¬codeComp (by decide) sx sy s t) :
    HasPChainCut (by decide) sx sy s t := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  have h01 : i0 ≠ i1 := by decide
  apply hasPChainCut_of_three_sides (by decide) sx sy _ _ hinc
  · refine ⟨.portX (.base i0), .portX (.base i1), .portX (.extra x hx), trivial, trivial, trivial, ?_, ?_, ?_⟩
    · intro h; injection h with hp; injection hp with hi; exact h01 hi
    · intro h; injection h with hp; cases hp
    · intro h; injection h with hp; cases hp
  · refine ⟨.highY (.base i0), .highY (.base i1), .highY (.extra y hy), trivial, trivial, trivial, ?_, ?_, ?_⟩
    · intro h; injection h with hp; injection hp with hi; exact h01 hi
    · intro h; injection h with hp; cases hp
    · intro h; injection h with hp; cases hp

theorem intentEdge_symm {k : Nat} {hk : 0 < k} {sx sy : Fin k → Bool}
    {D E : Col k sx sy → Prop} (h : intentEdge hk sx sy D E) :
    intentEdge hk sx sy E D :=
  h.elim Or.inr Or.inl

private theorem intentEdge_intents {k : Nat} {hk : 0 < k} {sx sy : Fin k → Bool}
    {D E : Col k sx sy → Prop} (h : intentEdge hk sx sy D E) :
    IsIntent hk sx sy D ∧ IsIntent hk sx sy E := by
  rcases h with ⟨hD, hE, _, _⟩ | ⟨hE, hD, _, _⟩ <;> exact ⟨hD, hE⟩

/-- Membership in the maximal `P`-chain `P(p, q)` on actual row-intersection intents. -/
def IntentPChain {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (p : Port sx) (q : Port sy) (D : Col k sx sy → Prop) : Prop :=
  ∃ w : Code k sx sy, D = eval hk sx sy w ∧ PChain p q w

theorem intentPChain_comp {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (p : Port sx) (q : Port sy) {D E : Col k sx sy → Prop}
    (hD : IntentPChain (by omega) sx sy p q D)
    (hE : IntentPChain (by omega) sx sy p q E) :
    intentComp D E := by
  obtain ⟨u, rfl, hu⟩ := hD
  obtain ⟨v, rfl, hv⟩ := hE
  rcases pChain_comp (by omega) sx sy p q hu hv with h | h
  · exact .inl ((subset_eval_iff hk2 sx sy u v).mpr h)
  · exact .inr ((subset_eval_iff hk2 sx sy v u).mpr h)

theorem intentPChain_maximal {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    (p : Port sx) (q : Port sy) {D : Col k sx sy → Prop}
    (hI : IsIntent (by omega) sx sy D)
    (h : ∀ E, IntentPChain (by omega) sx sy p q E → intentComp D E) :
    IntentPChain (by omega) sx sy p q D := by
  obtain ⟨w, rfl⟩ := (isIntent_iff hk2 sx sy D).mp hI
  refine ⟨w, rfl, pChain_maximal (by omega) sx sy p q fun u hu => ?_⟩
  rcases h (eval (by omega) sx sy u) ⟨u, rfl, hu⟩ with hle | hge
  · exact .inl ((subset_eval_iff hk2 sx sy w u).mp hle)
  · exact .inr ((subset_eval_iff hk2 sx sy u w).mp hge)

/-- A `Cut` in the actual row-intersection cover graph whose separator `left ∩ right`
is contained in a single maximal `P`-chain `IntentPChain hk sx sy p q`. -/
def HasIntentPChainCut {k : Nat} (hk : 0 < k) (sx sy : Fin k → Bool)
    (A B : Col k sx sy → Prop) : Prop :=
  ∃ (p : Port sx) (q : Port sy) (c : Cut (intentEdge hk sx sy) intentComp A B),
    ∀ D, c.left D → c.right D → IntentPChain hk sx sy p q D ∧ D ≠ A ∧ D ≠ B

theorem hasIntentPChainCut_chainSeparates {k : Nat} {hk : 0 < k} {sx sy : Fin k → Bool}
    {A B : Col k sx sy → Prop} (h : HasIntentPChainCut hk sx sy A B) :
    ∃ p q C, (∀ D, C D → IntentPChain hk sx sy p q D) ∧
      ChainSeparates (intentEdge hk sx sy) intentComp C A B := by
  obtain ⟨p, q, c, hc⟩ := h
  refine ⟨p, q, fun D => c.left D ∧ c.right D, fun D ⟨lD, rD⟩ => (hc D lD rD).1, ?_⟩
  refine ⟨fun heq => c.finish.2 (heq ▸ c.start.1),
    fun ⟨_, rA⟩ => c.start.2 rA,
    fun ⟨lB, _⟩ => c.finish.2 lB,
    fun D E ⟨lD, rD⟩ ⟨lE, rE⟩ => c.chain D E lD rD lE rE,
    fun vs path => crosses c path⟩

theorem hasIntentPChainCut_of_code {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    {u v : Code k sx sy} (h : HasPChainCut (by omega) sx sy u v) :
    HasIntentPChainCut (by omega) sx sy
      (eval (by omega) sx sy u) (eval (by omega) sx sy v) := by
  let hk : 0 < k := by omega
  let ev := eval hk sx sy
  obtain ⟨p, q, c, hc⟩ := h
  let L' (D : Col k sx sy → Prop) : Prop := ∃ w, D = ev w ∧ c.left w
  let R' (D : Col k sx sy → Prop) : Prop := (¬IsIntent hk sx sy D) ∨ ∃ w, D = ev w ∧ c.right w
  have sepMem : ∀ D, L' D → R' D → IntentPChain hk sx sy p q D ∧ D ≠ ev u ∧ D ≠ ev v := by
    intro D ⟨w, hw, lw⟩ rD
    have hID : IsIntent hk sx sy D := hw ▸ isIntent_eval hk2 sx sy w
    obtain ⟨w', hw', rw'⟩ := rD.resolve_left (fun hn => hn hID)
    have hww' : w = w' := eval_injective hk2 sx sy (hw.symm.trans hw')
    subst hww'
    obtain ⟨hpq, hnu, hnv⟩ := hc w lw rw'
    exact ⟨⟨w, hw, hpq⟩,
      fun heq => hnu (eval_injective hk2 sx sy (hw.symm.trans heq)),
      fun heq => hnv (eval_injective hk2 sx sy (hw.symm.trans heq))⟩
  refine ⟨p, q,
    { left := L'
      right := R'
      start := ⟨⟨u, rfl, c.start.1⟩, fun rA => by
        rcases rA with hn | ⟨w, hw, rw'⟩
        · exact hn (isIntent_eval hk2 sx sy u)
        · exact c.start.2 (eval_injective hk2 sx sy hw ▸ rw')⟩
      finish := ⟨.inr ⟨v, rfl, c.finish.1⟩, fun ⟨w, hw, lw⟩ =>
        c.finish.2 (eval_injective hk2 sx sy hw ▸ lw)⟩
      cover := fun D E hDE => by
        obtain ⟨hID, hIE⟩ := intentEdge_intents hDE
        obtain ⟨d, rfl⟩ := (isIntent_iff hk2 sx sy D).mp hID
        obtain ⟨e, rfl⟩ := (isIntent_iff hk2 sx sy E).mp hIE
        have hce : codeEdge hk sx sy d e := by
          rcases hDE with hc' | hc'
          · exact .inl ((intentCover_eval_iff hk2 sx sy d e).mp hc')
          · exact .inr ((intentCover_eval_iff hk2 sx sy e d).mp hc')
        rcases c.cover d e hce with ⟨ld, le⟩ | ⟨rd, re⟩
        · exact .inl ⟨⟨d, rfl, ld⟩, ⟨e, rfl, le⟩⟩
        · exact .inr ⟨.inr ⟨d, rfl, rd⟩, .inr ⟨e, rfl, re⟩⟩
      chain := fun D E lD rD lE rE =>
        intentPChain_comp hk2 sx sy p q (sepMem D lD rD).1 (sepMem E lE rE).1
    }, sepMem⟩

def codeCut_of_intentCut {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool)
    {u v : Code k sx sy}
    (c : Cut (intentEdge (by omega) sx sy) intentComp
      (eval (by omega) sx sy u) (eval (by omega) sx sy v)) :
    Cut (codeEdge (by omega) sx sy) (codeComp (by omega) sx sy) u v :=
  let hk : 0 < k := by omega
  let ev := eval hk sx sy
  { left := fun w => c.left (ev w)
    right := fun w => c.right (ev w)
    start := c.start
    finish := c.finish
    cover := fun d e hde => by
      apply c.cover (ev d) (ev e)
      rcases hde with hc | hc
      · exact .inl ((intentCover_eval_iff hk2 sx sy d e).mpr hc)
      · exact .inr ((intentCover_eval_iff hk2 sx sy e d).mpr hc)
    chain := fun d e ld rd le re => by
      rcases c.chain (ev d) (ev e) ld rd le re with h | h
      · exact .inl ((subset_eval_iff hk2 sx sy d e).mp h)
      · exact .inr ((subset_eval_iff hk2 sx sy e d).mp h) }

/-- Main all-size separator theorem (`k ≥ 3`) on actual row-intersection intents:
every incomparable pair of intents admits a maximal `P`-chain `Cut`. -/
theorem separator_of_three_le {k : Nat} (hk3 : 3 ≤ k) (sx sy : Fin k → Bool)
    {A B : Col k sx sy → Prop}
    (hA : IsIntent (by omega) sx sy A) (hB : IsIntent (by omega) sx sy B)
    (hinc : ¬intentComp A B) :
    HasIntentPChainCut (by omega) sx sy A B := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨u, rfl⟩ := (isIntent_iff hk2 sx sy A).mp hA
  obtain ⟨v, rfl⟩ := (isIntent_iff hk2 sx sy B).mp hB
  have hinc_code : ¬codeComp (by omega) sx sy u v := by
    rintro (h | h)
    · exact hinc (.inl ((subset_eval_iff hk2 sx sy u v).mpr h))
    · exact hinc (.inr ((subset_eval_iff hk2 sx sy v u).mpr h))
  exact hasIntentPChainCut_of_code hk2 sx sy (codeSeparator_of_three_le hk3 sx sy hinc_code)

/-- Exact `C_4` (`k = 2`) separator classification on actual row-intersection intents:
every incomparable pair of intents admits a chain separator in the cover graph iff
both shores split at least one vertex, in which case a maximal `P`-chain `Cut` exists. -/
theorem c4_separator_iff (sx sy : Fin 2 → Bool) :
    (∀ A B : Col 2 sx sy → Prop,
      IsIntent (by decide) sx sy A → IsIntent (by decide) sx sy B →
      ¬intentComp A B →
      ∃ C, ChainSeparates (intentEdge (by decide) sx sy) intentComp C A B) ↔
      (∃ x, sx x = true) ∧ (∃ y, sy y = true) := by
  constructor
  · intro hall
    refine (c4_codeSeparator_iff sx sy).mp (fun u v hinc_code => ?_)
    have hinc : ¬intentComp (eval (by decide) sx sy u) (eval (by decide) sx sy v) := by
      rintro (h | h)
      · exact hinc_code (.inl ((subset_eval_iff (by decide) sx sy u v).mp h))
      · exact hinc_code (.inr ((subset_eval_iff (by decide) sx sy v u).mp h))
    obtain ⟨C, hC⟩ := hall _ _
      (isIntent_eval (by decide) sx sy u)
      (isIntent_eval (by decide) sx sy v) hinc
    obtain ⟨c⟩ := (cut_iff_chainSeparates (@intentEdge_symm 2 (by decide) sx sy)).mpr ⟨C, hC⟩
    exact ⟨codeCut_of_intentCut (by decide) sx sy c⟩
  · rintro ⟨hx, hy⟩ A B hA hB hinc
    obtain ⟨u, rfl⟩ := (isIntent_iff (by decide) sx sy A).mp hA
    obtain ⟨v, rfl⟩ := (isIntent_iff (by decide) sx sy B).mp hB
    have hinc_code : ¬codeComp (by decide) sx sy u v := by
      rintro (h | h)
      · exact hinc (.inl ((subset_eval_iff (by decide) sx sy u v).mpr h))
      · exact hinc (.inr ((subset_eval_iff (by decide) sx sy v u).mpr h))
    have hpc := hasIntentPChainCut_of_code (by decide) sx sy
      (c4_pChainCut_of_both_splits hx hy hinc_code)
    obtain ⟨_, _, C, _, hC⟩ := hasIntentPChainCut_chainSeparates hpc
    exact ⟨C, hC⟩

/-- Complete all-size (`k ≥ 2`) necessary and sufficient classification of split-cycle
matrices whose concept lattices satisfy the chain-separator property on all incomparable
pairs of row-intersection intents (equivalently, the maximal `P`-chain separator property). -/
theorem allSize_separator_iff {k : Nat} (hk2 : 2 ≤ k) (sx sy : Fin k → Bool) :
    (∀ A B : Col k sx sy → Prop,
      IsIntent (by omega) sx sy A → IsIntent (by omega) sx sy B →
      ¬intentComp A B →
      ∃ C, ChainSeparates (intentEdge (by omega) sx sy) intentComp C A B) ↔
      (3 ≤ k ∨ (k = 2 ∧ (∃ x, sx x = true) ∧ (∃ y, sy y = true))) := by
  by_cases hk3 : 3 ≤ k
  · constructor
    · intro _; exact .inl hk3
    · intro _ A B hA hB hinc
      obtain ⟨_, _, C, _, hC⟩ := hasIntentPChainCut_chainSeparates
        (separator_of_three_le hk3 sx sy hA hB hinc)
      exact ⟨C, hC⟩
  · have hk_eq : k = 2 := by omega
    subst hk_eq
    constructor
    · intro hall
      exact .inr ⟨rfl, (c4_separator_iff sx sy).mp hall⟩
    · rintro (h3 | ⟨_, hx, hy⟩)
      · omega
      · exact (c4_separator_iff sx sy).mpr ⟨hx, hy⟩

end Separators
end SplitCycles.AllSize

#print axioms SplitCycles.AllSize.chordalBipartite
#print axioms SplitCycles.AllSize.isIntent_iff
#print axioms SplitCycles.AllSize.intentCover_eval_iff
#print axioms SplitCycles.AllSize.noChainBags
#print axioms SplitCycles.AllSize.intentPChain_maximal
#print axioms SplitCycles.AllSize.separator_of_three_le
#print axioms SplitCycles.AllSize.c4_separator_iff
#print axioms SplitCycles.AllSize.allSize_separator_iff
