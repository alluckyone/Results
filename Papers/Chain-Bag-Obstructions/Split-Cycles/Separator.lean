import Std

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096

namespace SplitSeparator

/- Cutting a tree edge gives two sides. Every occurrence subtree meeting
both sides crosses that edge, so all such vertices occur in a common bag. -/
variable {V : Type}

structure Cut (edge comp : V → V → Prop) (s t : V) where
  left : V → Prop
  right : V → Prop
  start : left s ∧ ¬right s
  finish : right t ∧ ¬left t
  cover : ∀ a b, edge a b → (left a ∧ left b) ∨ (right a ∧ right b)
  chain : ∀ a b, left a → right a → left b → right b → comp a b

def Path (edge : V → V → Prop) (t : V) : V → List V → Prop
  | s, [] => edge s t
  | s, v :: vs => edge s v ∧ Path edge t v vs

theorem crosses {edge comp : V → V → Prop} {s t : V} (c : Cut edge comp s t)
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

/-- Occurrence subtrees in a rooted decomposition. The root of each
subtree is its unique node of least depth. -/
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

theorem separateDeeper {T : Type} {valid : V → Prop} {edge comp : V → V → Prop}
    (M : Model V T valid edge comp) (s t : V) (hs : valid s) (ht : valid t) (apart : ¬comp s t)
    (d : M.depth (M.root s) ≤ M.depth (M.root t)) : Nonempty (Cut edge comp s t) := by
  let L := fun v => ¬M.anc (M.root t) (M.root v)
  let R := fun v => ∃ z, M.occ v z ∧ M.anc (M.root t) z
  have outside : ¬R s := by
    rintro ⟨z, sz, tz⟩
    exact apart (M.chains _ _ _ (M.path sz (M.along (M.above sz) tz d) tz) (M.mem t ht))
  have boundary (v : V) (l : L v) (r : R v) : M.occ v (M.root t) := by
    obtain ⟨z, vz, tz⟩ := r
    rcases Nat.le_total (M.depth (M.root v)) (M.depth (M.root t)) with vt | tv
    · exact M.path vz (M.along (M.above vz) tz vt) tz
    · exact (l (M.along tz (M.above vz) tv)).elim
  have tt := M.above (M.mem t ht)
  refine ⟨⟨L, R, ⟨fun h => outside ⟨_, M.mem s hs, h⟩, outside⟩,
    ⟨⟨_, M.mem t ht, tt⟩, fun h => h tt⟩, ?_, ?_⟩⟩
  · intro a b e
    obtain ⟨z, az, bz⟩ := M.covers a b e
    by_cases h : M.anc (M.root t) z
    · exact .inr ⟨⟨z, az, h⟩, z, bz, h⟩
    · exact .inl ⟨fun x => h (M.trans x (M.above az)), fun x => h (M.trans x (M.above bz))⟩
  · exact fun a b al ar bl br => M.chains a b _ (boundary a al ar) (boundary b bl br)

theorem separate {T : Type} {valid : V → Prop} {edge comp : V → V → Prop}
    (M : Model V T valid edge comp) (s t : V) (hs : valid s) (ht : valid t)
    (st : ¬comp s t) (ts : ¬comp t s) :
    Nonempty (Cut edge comp s t) := by
  rcases Nat.le_total (M.depth (M.root s)) (M.depth (M.root t)) with d | d
  · exact separateDeeper M s t hs ht st d
  · obtain ⟨c⟩ := separateDeeper M t s ht hs ts d
    exact ⟨⟨c.right, c.left, c.finish, c.start, fun a b h => (c.cover a b h).symm,
      fun a b ar al br bl => c.chain a b al ar bl br⟩⟩

#print axioms crosses
#print axioms separate

end SplitSeparator
