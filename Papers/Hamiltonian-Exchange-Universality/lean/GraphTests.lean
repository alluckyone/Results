import Projection

namespace Exchange

/-- An explicit vertex table and an edge table in a single orientation.
The decision procedure does not use the formula or any gadget labels. -/
structure Table (V : Type) where
  vs : List V
  es : List (V × V)

namespace Table
variable {V α : Type} (G : Table V)

abbrev Mask (V : Type) := List (V × V)
abbrev State (V : Type) := V × V → Bool

def well := G.vs.Nodup ∧ G.es.Nodup ∧ ∀ p ∈ G.es,
  (p.1 ∈ G.vs ∧ p.2 ∈ G.vs) ∧ p.1 ≠ p.2 ∧ p.swap ∉ G.es

def supports (X : State V) := ∀ p, X p = true → p ∈ G.es
def adj (X : State V) (u v : V) := X (u,v) = true ∨ X (v,u) = true
def fromRoots (X : State V) (rs : List V) (v : V) :=
  ∃ u ∈ rs, Reach (· ∈ G.vs) (adj X) u v

def covered (X : State V) (k : Nat) :=
  ∃ rs : List V, rs.length ≤ k ∧ ∀ v ∈ G.vs, G.fromRoots X rs v

def mark [DecidableEq α] (xs : List α) (a : α) := decide (a ∈ xs)

@[simp] theorem marked [DecidableEq α] (xs : List α) (a : α) :
    mark xs a = true ↔ a ∈ xs := by simp [mark]

theorem encode [DecidableEq V] {X} (h : G.supports X) : mark (G.es.filter X) = X := by
  funext p
  rw [Bool.eq_iff_iff,marked,List.mem_filter]
  exact ⟨And.right,fun m => ⟨h p m,m⟩⟩

def subset [DecidableEq α] (xs ys : List α) := xs.all (mark ys)

theorem subset_iff [DecidableEq α] (xs ys : List α) : subset xs ys = true ↔ xs ⊆ ys := by
  simp only [subset,List.all_eq_true,marked]
  exact ⟨fun h _ => h _,fun h _ m => h m⟩

variable [DecidableEq V]

def star (v : V) := G.es.filter fun p => decide (v = p.1 ∨ v = p.2)

def two (X : State V) := G.supports X ∧ ∀ v ∈ G.vs, (G.star v).countP X = 2
def allowed (k : Nat) (X : State V) := G.two X ∧ G.covered X k
def move (X Y : State V) := Network.joined (· ∈ G.vs) (delta X Y) ∧
  ∀ v ∈ G.vs, Network.trades X Y (G.star v)

def degree (x : Mask V) := subset x G.es &&
  G.vs.all fun v => (G.star v).countP (mark x) == 2

def same (x y : Mask V) := subset x y && subset y x

theorem degree_iff (x : Mask V) : G.degree x = true ↔ G.two (mark x) := by
  simp only [degree,two,supports,Bool.and_eq_true,subset_iff,List.all_eq_true,beq_iff_eq,marked]
  exact and_congr_left' ⟨fun h _ m => h m,fun h _ => h _⟩

theorem same_iff (x y : Mask V) : same x y = true ↔ mark x = mark y := by
  rw [same,Bool.and_eq_true,subset_iff,subset_iff]
  constructor
  · rintro ⟨a,b⟩; funext p; rw [Bool.eq_iff_iff,marked,marked]; exact ⟨@a p,@b p⟩
  · intro h
    have e (p) : p ∈ x ↔ p ∈ y := by rw [← marked,h,marked]
    exact ⟨fun {_} => (e _).mp,fun {_} => (e _).mpr⟩

/-- All elementary tests below scan only the input, current masks or one star. -/
def closed (X : State V) (c : List V) :=
  G.es.all fun p => !X p || (mark c p.1 == mark c p.2)

def wall (x : Mask V) (rs c : List V) :=
  !(G.closed (mark x) c && subset rs c) || subset G.vs c

private theorem closed_iff {X} (h : G.supports X) (c : List V) :
    G.closed X c = true ↔ ∀ p, X p = true → (p.1 ∈ c ↔ p.2 ∈ c) := by
  rw [closed,List.all_eq_true]
  constructor
  · intro a p e
    have b := a p (h _ e)
    rwa [e,Bool.not_true,Bool.false_or,beq_iff_eq,Bool.eq_iff_iff,marked,marked] at b
  · intro a p _
    cases e : X p
    · rfl
    · rw [Bool.not_true,Bool.false_or,beq_iff_eq,Bool.eq_iff_iff,marked,marked]; exact a p e

private theorem wall_iff {x : Mask V} (h : G.supports (mark x)) (rs c : List V) :
    G.wall x rs c = true ↔
      (∀ p, mark x p = true → (p.1 ∈ c ↔ p.2 ∈ c)) → rs ⊆ c → G.vs ⊆ c := by
  rw [← G.closed_iff h,← subset_iff,← subset_iff,wall]
  cases G.closed (mark x) c <;> cases subset rs c <;> simp

omit [DecidableEq V] in
private theorem propagate {X : State V} {c : List V} {u v}
    (closed : ∀ p, X p = true → (p.1 ∈ c ↔ p.2 ∈ c))
    (r : Reach (· ∈ G.vs) (adj X) u v) : u ∈ c ↔ v ∈ c := by
  obtain ⟨_,w⟩ := r
  induction w with
  | nil => exact Iff.rfl
  | @cons a b _ _ _ e _ ih =>
    rcases e with m|m
    · exact (closed (a,b) m).trans ih
    · exact (closed (b,a) m).symm.trans ih

variable (ok : G.well)
include ok

/-- A set of roots covers iff no closed set containing it misses a
vertex. This test uses quantified vertex masks, not a connectivity oracle. -/
theorem cover_iff {x : Mask V} (h : G.supports (mark x)) (k : Nat) :
    G.covered (mark x) k ↔ ∃ rs, rs.Sublist G.vs ∧ rs.length ≤ k ∧
      ∀ c, c.Sublist G.vs → G.wall x rs c = true := by
  constructor
  · rintro ⟨ys,b,a⟩
    let rs := G.vs.filter (mark ys)
    have sub : rs.Sublist G.vs := List.filter_sublist
    refine ⟨rs,sub,Nat.le_trans (lower_card (sub.nodup ok.1)
      (fun v m => (marked _ _).mp (List.mem_filter.mp m).2)) b,fun c _ => ?_⟩
    apply (G.wall_iff h rs c).mpr
    intro cl contains v hv
    obtain ⟨u,m,n,w⟩ := a v hv
    exact (G.propagate cl ⟨n,w⟩).mp
      (contains (List.mem_filter.mpr ⟨w.start,(marked _ _).mpr m⟩))
  · classical
    rintro ⟨rs,sub,b,test⟩
    let R := G.fromRoots (mark x) rs
    let c := G.vs.filter fun v => decide (R v)
    have mem (v) : v ∈ c ↔ v ∈ G.vs ∧ R v := by simp [c]
    have closed (p) (e : mark x p = true) : p.1 ∈ c ↔ p.2 ∈ c := by
      obtain ⟨a,b⟩ := (ok.2.2 p (h _ e)).1
      rw [mem,mem,and_iff_right a,and_iff_right b]
      constructor
      · rintro ⟨u,m,w⟩; exact ⟨u,m,w.trans ⟨1,.single a (.inl e) b⟩⟩
      · rintro ⟨u,m,w⟩; exact ⟨u,m,w.trans ⟨1,.single b (.inr e) a⟩⟩
    have roots : rs ⊆ c := fun {u} m =>
      (mem u).mpr ⟨sub.subset m,u,m,0,.nil (sub.subset m)⟩
    have all := (G.wall_iff h rs c).mp (test _ List.filter_sublist) closed roots
    exact ⟨rs,b,fun v m => ((mem v).mp (all m)).2⟩

def changed (x y : Mask V) (p : V × V) := mark x p != mark y p

omit ok in
private theorem change_iff (x y : Mask V) (p : V × V) :
    changed x y p = true ↔ delta (mark x) (mark y) p.1 p.2 := by
  rw [changed,bne_iff_ne,delta,← Bool.eq_iff_iff]

def balanced (x y : Mask V) (v : V) :=
  let lost := (G.star v).countP fun p => mark x p && !mark y p
  let gained := (G.star v).countP fun p => mark y p && !mark x p
  lost == gained && decide (lost ≤ 1)

def localMove (x y : Mask V) := G.es.any (changed x y) && G.vs.all (G.balanced x y)

def uncut (x y : Mask V) (c : List V) := !G.closed (changed x y) c ||
  G.es.all fun a => !changed x y a ||
    G.es.all fun b => !changed x y b || (mark c a.1 == mark c b.1)

theorem move_iff {x y : Mask V} (a : G.supports (mark x)) (b : G.supports (mark y)) :
    G.move (mark x) (mark y) ↔ G.localMove x y = true ∧
      ∀ c, c.Sublist G.vs → G.uncut x y c = true := by
  have sub {u v} (e : delta (mark x) (mark y) u v) := (delta_edge e).elim (a _) (b _)
  have okp : G.supports (changed x y) := fun p h => sub ((change_iff x y p).mp h)
  have ne : G.es.any (changed x y) = true ↔ ∃ u v, delta (mark x) (mark y) u v := by
    rw [List.any_eq_true]
    exact ⟨fun ⟨p,_,h⟩ => ⟨p.1,p.2,(change_iff x y p).mp h⟩,
      fun ⟨u,v,e⟩ => ⟨(u,v),sub e,(change_iff x y _).mpr e⟩⟩
  have trades (v) : G.balanced x y v = true ↔ Network.trades (mark x) (mark y) (G.star v) := by
    simp [balanced,Network.trades]
  rw [move,← Network.piece_iff (P := (· ∈ G.vs)) (D := delta (mark x) (mark y))
    (fun _ _ e => (ok.2.2 _ (sub e)).1),Piece,localMove,
    Bool.and_eq_true,ne,List.all_eq_true]
  simp only [trades]
  constructor
  · rintro ⟨⟨m,mono⟩,t⟩
    refine ⟨⟨m,t⟩,fun c _ => ?_⟩
    rw [uncut,Bool.or_eq_true]
    cases h : G.closed (changed x y) c
    · exact .inl rfl
    right
    have cl := (G.closed_iff okp c).mp h
    apply List.all_eq_true.mpr
    intro p _
    cases e : changed x y p
    · rfl
    simp only [Bool.not_true,Bool.false_or,List.all_eq_true]
    intro q _
    cases f : changed x y q
    · rfl
    have z := mono (· ∈ c) (fun u v r => cl (u,v) ((change_iff _ _ _).mpr r))
      _ _ _ _ ((change_iff _ _ _).mp e) ((change_iff _ _ _).mp f)
    rw [Bool.not_true,Bool.false_or,beq_iff_eq,Bool.eq_iff_iff,marked,marked]
    exact z
  · classical
    rintro ⟨⟨m,t⟩,test⟩
    refine ⟨⟨m,?_⟩,t⟩
    intro U mono u v w z e f
    let c := G.vs.filter fun a => decide (U a)
    have mem (a) (h : a ∈ G.vs) : a ∈ c ↔ U a := by simp [c,h]
    have cl : G.closed (changed x y) c = true := by
      apply (G.closed_iff okp c).mpr
      intro p r
      obtain ⟨l,g⟩ := (ok.2.2 p (okp _ r)).1
      rw [mem _ l,mem _ g]
      exact mono _ _ ((change_iff _ _ _).mp r)
    have s := test c List.filter_sublist
    simp only [uncut,cl,Bool.not_true,Bool.false_or,List.all_eq_true] at s
    have p := s (u,v) (sub e)
    rw [(change_iff _ _ _).mpr e,Bool.not_true,Bool.false_or] at p
    have q := List.all_eq_true.mp p (w,z) (sub f)
    rw [(change_iff _ _ _).mpr f,Bool.not_true,Bool.false_or,beq_iff_eq,
      Bool.eq_iff_iff,marked,marked,mem _ (ok.2.2 _ (sub e)).1.1,mem _ (ok.2.2 _ (sub f)).1.1] at q
    exact q

#print axioms encode
#print axioms degree_iff
#print axioms cover_iff
#print axioms move_iff
end Table
end Exchange
