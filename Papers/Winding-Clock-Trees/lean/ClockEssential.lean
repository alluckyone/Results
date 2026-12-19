import ClockBasis
import ClockForms

namespace Exchange.Seam.Clock
variable {E : Type} {G : Graph E} {s : Mask E} {W : Nat}

namespace TourLoop
private def paint (red : Mask E → Mask E → Nat) : Form E := fun x y => decide (red x y = 1)

private def total (red : Mask E → Mask E → Nat) : Mask E → List (Mask E) → Nat
  | _,[] => 0
  | x,y::w => red x y + total red y w

private theorem tallied (red : Mask E → Mask E → Nat) {x y w} (p : Script G x w y) :
    Count G red x y w.length (total red x w) := by
  induction p with
  | nil h => exact .nil h
  | cons a m _ ih => exact .cons a m ih

private theorem script_of_count {red x y n j} (p : Count G red x y n j) :
    ∃ w, Script G x w y ∧ w.length = n ∧ total red x w = j := by
  induction p with
  | nil h => exact ⟨[],.nil h,rfl,rfl⟩
  | cons a m _ ih =>
    obtain ⟨w,k,rfl,rfl⟩ := ih
    exact ⟨_,.cons a m k,rfl,rfl⟩

private theorem painted {red} (h : Threshold G s W red) (x w) :
    scan (paint red) x w = true ↔ total red x w % 2 = 1 := by
  induction w generalizing x with
  | nil => simp [scan,total]
  | cons y w ih =>
    have xor : ∀ a b : Bool, (a ^^ b) = true ↔ ¬(a=true ↔ b=true) := by decide
    rw [scan,total,xor,ih]
    have := (h.1 x y).1
    simp only [paint,decide_eq_true_eq]; omega

private theorem exact_zero {f} (e : Exact G s f) (c : TourLoop G s) : c.bit f = false := by
  obtain ⟨F,p⟩ := e
  have follows {x w y} (q : Script G x w y) (r : Reach (G.Tour []) G.move s x) :
      F x = (scan f x w ^^ F y) := by
    induction q with
    | nil => simp [scan]
    | cons a m b ih =>
      rw [scan,Bool.xor_assoc,← ih (r.trans ⟨1,.single a m b.start⟩)]
      exact p _ _ r b.start m
  exact (by decide : ∀ a b : Bool, a = (b ^^ a) → b = false) _ _ (follows c.path c.reach)

open Classical in
private noncomputable def restrict (G : Graph E) (s : Mask E) (f : Form E) : Form E :=
  fun x y => if Reach (G.Tour []) G.move s x then f x y else false

private theorem flat_short {f : Form E} (sym : Sym f)
    (small : ∀ z : TourLoop G s, z.len ≤ 4 → z.bit f = false) :
    Flat (G.Tour []) G.move (restrict G s f) := by
  have along {x y} (a : G.Tour [] x) (b : G.Tour [] y) (m : G.move x y) :
      Reach (G.Tour []) G.move s x ↔ Reach (G.Tour []) G.move s y :=
    ⟨fun r => r.trans ⟨1,.single a m b⟩,fun r => r.trans ⟨1,.single b (Graph.reverse m) a⟩⟩
  constructor
  · intro x y a b m
    by_cases h : Reach (G.Tour []) G.move s x
    · simp only [restrict,if_pos h,if_pos ((along a b m).mp h),sym x y]
    · simp only [restrict,if_neg h,if_neg (mt (along a b m).mpr h)]
  · intro x y t a b d i j k
    by_cases h : Reach (G.Tour []) G.move s x
    · simp only [restrict,if_pos h,if_pos ((along a b i).mp h)]
      have u := small ⟨x,[y,t,x],h,.cons a i (.cons b k (.cons d (Graph.reverse j) (.nil a)))⟩
        (by simp [len])
      simp only [bit,scan,Bool.xor_false,sym t x,← Bool.xor_assoc] at u
      exact (by decide : ∀ r q : Bool, (r ^^ q) = false → q = r) _ _ u
    · simp [restrict,h,mt (along a b i).mpr h]
  · intro x y u t a b c d i j k l
    by_cases h : Reach (G.Tour []) G.move s x
    · simp only [restrict,if_pos h,if_pos ((along a b i).mp h),if_pos ((along a c j).mp h)]
      have v := small ⟨x,[y,t,u,x],h,.cons a i (.cons b k
        (.cons d (Graph.reverse l) (.cons c (Graph.reverse j) (.nil a))))⟩ (by simp [len])
      simp only [bit,scan,Bool.xor_false,sym t u,sym u x] at v
      exact (by decide : ∀ r q m n : Bool,
        (r ^^ (q ^^ (m ^^ n))) = false → (r ^^ q) = (n ^^ m)) _ _ _ _ v
    · simp [restrict,h,mt (along a b i).mpr h,mt (along a c j).mpr h]

private theorem long_cycle {f : Form E}
    (rigid : ∀ g, Flat (G.Tour []) G.move g → Exact G s g ∨ Exact G s (add g f))
    {l r : List (TourLoop G s)} {c : TourLoop G s} (b : MinimumBasis (l ++ c::r))
    (large : 4 < c.len) :
    c.bit f = true ∧ (∀ d ∈ l ++ r, d.bit f = false) ∧
      ∀ z : TourLoop G s, z.bit f = true → c.len ≤ z.len := by
  obtain ⟨g,t,o,v,low⟩ := pivot b
  have small (z : TourLoop G s) (m : z.len ≤ 4) : z.bit g = false := by
    apply Bool.eq_false_iff.mpr
    intro u
    have := low z u
    omega
  have same (z : TourLoop G s) : z.bit g = z.bit f := by
    rcases rigid _ (flat_short t small) with ⟨F,p⟩|⟨F,p⟩
    · have ex : Exact G s g := ⟨F,fun x y h a d => by
        simpa only [restrict,if_pos h] using p x y h a d⟩
      rw [exact_zero ex c] at o; contradiction
    · have ex : Exact G s (add g f) := ⟨F,fun x y h a d => by
        simpa only [add,restrict,if_pos h] using p x y h a d⟩
      have u := exact_zero ex z
      rw [bit_add] at u
      exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ u
  exact ⟨(same c).symm.trans o,fun d m => (same d).symm.trans (v d m),
    fun z u => low z ((same z).trans u)⟩

/-- The short part of every minimum basis generates all closed walks
below `W`, but not the one omitted cycle of length exactly `W`. -/
def Profile (G : Graph E) (s : Mask E) (W : Nat) :=
  (∃ b : List (TourLoop G s), MinimumBasis b) ∧
  (∀ b : List (TourLoop G s), Spans b → ∃ c ∈ b, W ≤ c.len) ∧
  ∀ b : List (TourLoop G s), MinimumBasis b →
    ∃ l c r, b = l ++ c::r ∧ c.len = W ∧ (∀ d ∈ l ++ r, d.len = 3 ∨ d.len = 4) ∧
      ¬Generates (l ++ r) c ∧ ∀ z : TourLoop G s, z.len < W → Generates (l ++ r) z

theorem profile (g : G.Regular) (a : G.Tour [] s) (h : OneBit G s W) (big : 4 < W) :
    Profile G s W := by
  obtain ⟨red,th,rigid⟩ := h
  let f := paint red
  have sym : Sym f := fun x y => by simp only [f,paint,(th.1 x y).2]
  have lower (z : TourLoop G s) (o : z.bit f = true) : W ≤ z.len :=
    (th.2 _ z.reach).2 _ _ (tallied red z.path) ((painted th _ _).mp o)
  have start : Reach (G.Tour []) G.move s s := ⟨0,.nil a⟩
  obtain ⟨_,p,k⟩ := (th.2 _ start).1
  obtain ⟨w,m,n,rfl⟩ := script_of_count p
  let z : TourLoop G s := ⟨s,w,start,m⟩
  have odd : z.bit f = true := (painted th _ _).mpr k
  have hit (b : List (TourLoop G s)) (t : Spans b) : ∃ c ∈ b, c.bit f = true := by
    apply Classical.byContradiction
    intro no
    have v := generates_iff.mp (t z) f sym
      (fun c e => Bool.eq_false_iff.mpr fun o => no ⟨c,e,o⟩)
    rw [v] at odd; contradiction
  refine ⟨minimum_exists g s,?_,?_⟩
  · intro b t
    obtain ⟨c,e,o⟩ := hit b t
    exact ⟨c,e,lower c o⟩
  intro b t
  obtain ⟨c,e,o⟩ := hit b t.spans
  obtain ⟨l,r,rfl⟩ := List.append_of_mem e
  have atLeast := lower c o
  obtain ⟨_,zero,low⟩ := long_cycle (f := f) rigid t (by omega)
  have upper : c.len ≤ W := Nat.le_trans (low z odd) (Nat.le_of_eq n)
  refine ⟨l,c,r,rfl,Nat.le_antisymm upper atLeast,?_,?_,?_⟩
  · intro d j
    have m := (remove_mem l r c d).mpr (.inr j)
    have size := (t.simple d m).1
    by_cases u : 4 < d.len
    · obtain ⟨l',r',e'⟩ := List.append_of_mem m
      have clash := (long_cycle (f := f) rigid (l := l') (r := r') (e' ▸ t) u).1
      rw [zero d j] at clash; contradiction
    · omega
  · intro u
    rw [generates_iff.mp u f sym zero] at o; contradiction
  · intro y q
    have even : y.bit f = false := Bool.eq_false_iff.mpr fun i => Nat.not_le_of_lt q (lower _ i)
    apply generates_iff.mpr
    intro u p v
    rw [cofactor t.spans sym o zero p v y,even,Bool.and_false]

#print axioms profile
end TourLoop
end Exchange.Seam.Clock
