import Peak
import SeamCensus

namespace Exchange.Seam.Clock
variable {E : Type} {G : Graph E} {s : Mask E}

/-- A closed script anywhere in the component of `s`. The list of
successive tours includes the closing copy, not the initial one. -/
structure TourLoop (G : Graph E) (s : Mask E) where
  base : Mask E
  steps : List (Mask E)
  reach : Reach (G.Tour []) G.move s base
  path : Script G base steps base

namespace TourLoop
abbrev Form (E : Type) := Mask E → Mask E → Bool
def Sym (f : Form E) := ∀ x y, f x y = f y x
def add (f g : Form E) : Form E := fun x y => f x y ^^ g x y

theorem Sym.add {f g : Form E} (a : Sym f) (b : Sym g) : Sym (TourLoop.add f g) :=
  fun x y => by simp only [TourLoop.add,a x y,b x y]

def scan (f : Form E) : Mask E → List (Mask E) → Bool
  | _,[] => false
  | x,y::w => f x y ^^ scan f y w

def bit (c : TourLoop G s) (f : Form E) := scan f c.base c.steps
def len (c : TourLoop G s) := c.steps.length
def Simple (c : TourLoop G s) := 3 ≤ c.len ∧ c.steps.Nodup

theorem bit_add (c : TourLoop G s) (f g) : c.bit (add f g) = (c.bit f ^^ c.bit g) := by
  suffices ∀ w x, scan (add f g) x w = (scan f x w ^^ scan g x w) from this _ _
  intro w
  induction w with
  | nil => intro; rfl
  | cons y w ih =>
    intro x
    simp only [scan,ih,add,Bool.xor_assoc]
    rw [Bool.xor_left_comm (g x y)]

private theorem cut (f : Form E) {x y z l r} (p : Script G x (l ++ y::r) z) :
    Script G x (l ++ [y]) y ∧ Script G y r z ∧
      scan f x (l ++ y::r) = (scan f x (l ++ [y]) ^^ scan f y r) := by
  induction l generalizing x with
  | nil =>
    cases p with
    | cons a m q => exact ⟨.cons a m (.nil q.start),q,by simp [scan]⟩
  | cons t l ih =>
    cases p with
    | cons a m q =>
      obtain ⟨b,c,e⟩ := ih q
      exact ⟨.cons a m b,c,by simp only [List.cons_append,scan,e,Bool.xor_assoc]⟩

private theorem splice (f : Form E) {x y z l r} (p : Script G x l y) (q : Script G y r z) :
    Script G x (l ++ r) z ∧ scan f x (l ++ r) = (scan f x l ^^ scan f y r) := by
  induction p with
  | nil => exact ⟨q,by simp [scan]⟩
  | cons a m _ ih =>
    obtain ⟨b,e⟩ := ih q
    exact ⟨.cons a m b,by simp only [List.cons_append,scan,e,Bool.xor_assoc]⟩

private theorem repeated {w : List (Mask E)} (h : ¬w.Nodup) :
    ∃ l y m r, w = l ++ y :: (m ++ y :: r) := by
  induction w with
  | nil => exact (h .nil).elim
  | cons x w ih =>
    by_cases u : x ∈ w
    · obtain ⟨m,r,e⟩ := List.append_of_mem u
      exact ⟨[],x,m,r,by rw [e]; rfl⟩
    obtain ⟨l,y,m,r,e⟩ := ih (fun d => h (List.nodup_cons.mpr ⟨u,d⟩))
    exact ⟨x::l,y,m,r,by rw [e]; rfl⟩

/-- A shortest odd closed walk is already a simple cycle. -/
theorem shortest_simple {f : Form E} (sym : Sym f) (c : TourLoop G s) (odd : c.bit f = true)
    (low : ∀ d : TourLoop G s, d.bit f = true → c.len ≤ d.len) : c.Simple := by
  obtain ⟨x,w,h,p⟩ := c
  change scan f x w = true at odd
  change ∀ d : TourLoop G s, d.bit f = true → w.length ≤ d.len at low
  constructor
  · change 3 ≤ w.length
    cases p with
    | nil => contradiction
    | cons _ m q =>
      cases q with
      | nil => exact (Graph.changed m rfl).elim
      | cons _ _ r =>
        cases r with
        | nil =>
          simp only [scan,Bool.xor_false] at odd
          rw [sym x _,Bool.xor_self] at odd
          contradiction
        | cons => simp
  · change w.Nodup
    apply Classical.byContradiction
    intro d
    obtain ⟨l,y,m,r,rfl⟩ := repeated d
    obtain ⟨a,b,e⟩ := cut f p
    obtain ⟨u,v,i⟩ := cut f b
    obtain ⟨k,j⟩ := splice f a v
    have g := h.trans ⟨_,scripts.mpr ⟨_,a,rfl⟩⟩
    cases z : scan f y (m ++ [y]) with
    | true =>
      have t := low ⟨y,_,g,u⟩ z
      simp only [len,List.length_append,List.length_cons,List.length_nil] at t
      omega
    | false =>
      rw [e,i,z,Bool.false_xor,← j] at odd
      have t := low ⟨x,_,h,k⟩ odd
      simp only [len,List.length_append,List.length_cons,List.length_nil] at t
      omega

private theorem simplify_odd {f : Form E} (sym : Sym f) (c : TourLoop G s)
    (odd : c.bit f = true) : ∃ d : TourLoop G s, d.Simple ∧ d.bit f = true ∧ d.len ≤ c.len := by
  obtain ⟨_,⟨d,u,rfl⟩,l⟩ := has_min
    (P := fun n => ∃ d : TourLoop G s, d.bit f = true ∧ d.len = n) ⟨c,odd,rfl⟩
  exact ⟨d,shortest_simple sym d u (fun z h => l _ ⟨z,h,rfl⟩),u,l _ ⟨c,odd,rfl⟩⟩

def sum : List (TourLoop G s) → Form E → Bool
  | [],_ => false
  | c::b,f => c.bit f ^^ sum b f

/-- Equality of binary undirected edge vectors, tested against every
symmetric marking (in particular against each single-edge indicator). -/
def Generates (b : List (TourLoop G s)) (c : TourLoop G s) :=
  ∃ a : List (TourLoop G s), (∀ d ∈ a, d ∈ b) ∧ ∀ f, Sym f → sum a f = c.bit f

def Spans (b : List (TourLoop G s)) := ∀ c, Generates b c

private theorem express (b : List (TourLoop G s)) (F : Form E → Bool)
    (lin : ∀ f g, F (add f g) = (F f ^^ F g))
    (zero : ∀ f, Sym f → (∀ c ∈ b, c.bit f = false) → F f = false) :
    ∃ a : List (TourLoop G s), (∀ d ∈ a, d ∈ b) ∧ ∀ f, Sym f → sum a f = F f := by
  induction b generalizing F with
  | nil => exact ⟨[],fun _ h => h,fun f p => (zero f p (by simp)).symm⟩
  | cons c b ih =>
    by_cases e : ∃ f, Sym f ∧ (∀ d ∈ b, d.bit f = false) ∧ c.bit f = true
    · obtain ⟨f,h,v,o⟩ := e
      let R (g : Form E) := F g ^^ (F f && c.bit g)
      have linear (g k) : R (add g k) = (R g ^^ R k) := by
        simp only [R,lin,bit_add]
        exact (by decide : ∀ a b d i j : Bool,
          ((a ^^ b) ^^ (d && (i ^^ j))) = ((a ^^ (d && i)) ^^ (b ^^ (d && j)))) _ _ _ _ _
      have kills (g) (p : Sym g) (q : ∀ d ∈ b, d.bit g = false) : R g = false := by
        cases a : c.bit g with
        | false => simp [R,a,zero g p (List.forall_mem_cons.mpr ⟨a,q⟩)]
        | true =>
          have u := zero (add g f) (p.add h) (List.forall_mem_cons.mpr
            ⟨by rw [bit_add,a,o]; rfl,fun d m => by rw [bit_add,q d m,v d m]; rfl⟩)
          simpa [R,a,lin] using u
      obtain ⟨a,t,w⟩ := ih R linear kills
      have sub (d) (m : d ∈ a) : d ∈ c::b := List.mem_cons_of_mem _ (t _ m)
      cases k : F f with
      | false => exact ⟨a,sub,fun g p => by simp [w g p,R,k]⟩
      | true =>
        refine ⟨c::a,List.forall_mem_cons.mpr ⟨.head _,sub⟩,?_⟩
        intro g p
        simp only [sum,w g p,R,k,Bool.true_and]
        rw [Bool.xor_left_comm,Bool.xor_self,Bool.xor_false]
    · have kills (f) (p : Sym f) (q : ∀ d ∈ b, d.bit f = false) : F f = false := by
        have z : c.bit f = false := Bool.eq_false_iff.mpr fun o => e ⟨f,p,q,o⟩
        exact zero f p (List.forall_mem_cons.mpr ⟨z,q⟩)
      obtain ⟨a,t,w⟩ := ih F lin kills
      exact ⟨a,fun d m => List.mem_cons_of_mem _ (t d m),w⟩

theorem generates_iff {b : List (TourLoop G s)} {c} :
    Generates b c ↔ ∀ f, Sym f → (∀ d ∈ b, d.bit f = false) → c.bit f = false := by
  constructor
  · rintro ⟨a,sub,p⟩ f h z
    rw [← p f h]
    clear p
    induction a with
    | nil => rfl
    | cons d a ih =>
      obtain ⟨m,n⟩ := List.forall_mem_cons.mp sub
      rw [sum,z d m,ih n]; rfl
  · exact express b _ c.bit_add

def weight : List (TourLoop G s) → Nat
  | [] => 0
  | c::b => c.len + weight b

/-- Positive weights: minimizing over spanning lists of simple cycles
automatically excludes every redundant member (see `pivot`). -/
structure MinimumBasis (b : List (TourLoop G s)) : Prop where
  simple : ∀ c ∈ b, c.Simple
  spans : Spans b
  best : ∀ a : List (TourLoop G s), (∀ c ∈ a, c.Simple) → Spans a → weight b ≤ weight a

private theorem all_simple (g : G.Regular) (s : Mask E) :
    ∃ b : List (TourLoop G s), (∀ c ∈ b, c.Simple) ∧ ∀ c, c.Simple → c ∈ b := by
  obtain ⟨Q⟩ := Census.exists_of_regular g
  let code (c : TourLoop G s) := (c.base,c.steps)
  let pool := Q.tours.flatMap fun x => (List.range (Q.tours.length+1)).flatMap fun n =>
    (Q.walks x n x).map (x,·)
  have covers (c : TourLoop G s) (p : c.Simple) : code c ∈ pool := by
    have inside {x w y} (r : Script G x w y) : ∀ t ∈ w, t ∈ Q.tours := by
      induction r with
      | nil => simp
      | cons _ _ tail ih => exact List.forall_mem_cons.mpr ⟨(Q.mem _).mpr tail.start,ih⟩
    have bound := lower_card p.2 (inside c.path)
    exact List.mem_flatMap.mpr ⟨_,(Q.mem _).mpr c.path.start,List.mem_flatMap.mpr
      ⟨c.len,List.mem_range.mpr (Nat.lt_succ_of_le bound),
        List.mem_map.mpr ⟨_,(Q.membership _ c.path.start _ _).mpr ⟨c.path,rfl⟩,rfl⟩⟩⟩
  suffices ∀ xs : List (Mask E × List (Mask E)), ∃ b : List (TourLoop G s),
      (∀ c ∈ b, c.Simple) ∧ ∀ c, c.Simple → code c ∈ xs → c ∈ b by
    obtain ⟨b,p,h⟩ := this pool
    exact ⟨b,p,fun c t => h c t (covers c t)⟩
  intro xs
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨b,p,h⟩ := ih
    by_cases e : ∃ d, d.Simple ∧ code d = x
    · obtain ⟨d,u,rfl⟩ := e
      refine ⟨d::b,List.forall_mem_cons.mpr ⟨u,p⟩,?_⟩
      intro c t m
      rcases List.mem_cons.mp m with eq|k
      · have same : c=d := by
          cases c; cases d
          simp only [code,Prod.mk.injEq] at eq
          obtain ⟨rfl,rfl⟩ := eq; rfl
        exact List.mem_cons.mpr (.inl same)
      · exact List.mem_cons_of_mem _ (h c t k)
    · exact ⟨b,p,fun c t m => h c t ((List.mem_cons.mp m).resolve_left (fun q => e ⟨c,t,q⟩))⟩

theorem minimum_exists (g : G.Regular) (s : Mask E) :
    ∃ b : List (TourLoop G s), MinimumBasis b := by
  obtain ⟨b,p,cover⟩ := all_simple g s
  have spans : Spans b := by
    intro c
    apply generates_iff.mpr
    intro f sym zero
    apply Bool.eq_false_iff.mpr
    intro odd
    obtain ⟨d,t,u,_⟩ := simplify_odd sym c odd
    rw [zero d (cover d t)] at u; contradiction
  obtain ⟨_,⟨a,k,l,rfl⟩,m⟩ := has_min (P := fun n =>
    ∃ a : List (TourLoop G s), (∀ c ∈ a, c.Simple) ∧ Spans a ∧ weight a=n) ⟨b,p,spans,rfl⟩
  exact ⟨a,k,l,fun u v w => m _ ⟨u,v,w,rfl⟩⟩

private theorem remove_weight (l r : List (TourLoop G s)) (c) :
    weight (l ++ c::r) = c.len + weight (l ++ r) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,weight,ih]; omega

theorem remove_mem (l r : List (TourLoop G s)) (c d) :
    d ∈ l ++ c::r ↔ d = c ∨ d ∈ l ++ r := by
  simp only [List.mem_append,List.mem_cons]
  exact or_left_comm

theorem cofactor {l r : List (TourLoop G s)} {c : TourLoop G s} (p : Spans (l ++ c::r))
    {f g} (sym : Sym f) (odd : c.bit f = true) (zero : ∀ d ∈ l ++ r, d.bit f = false)
    (t : Sym g) (u : ∀ d ∈ l ++ r, d.bit g = false) (z : TourLoop G s) :
    z.bit g = (c.bit g && z.bit f) := by
  have vanishes {q} (w : Sym q) (i : c.bit q = false)
      (j : ∀ e ∈ l ++ r, e.bit q = false) : z.bit q = false := by
    apply generates_iff.mp (p z) q w
    intro e m
    rcases (remove_mem l r c e).mp m with rfl|m
    · exact i
    · exact j e m
  cases i : c.bit g with
  | false => exact vanishes t i u
  | true =>
    have v := vanishes (t.add sym) (by rw [bit_add,i,odd]; rfl)
      (fun e m => by rw [bit_add,u e m,zero e m]; rfl)
    rw [bit_add] at v
    exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = (true && b)) _ _ v

/-- A dual certificate for each basis cycle. No shorter closed walk,
even one with repeated vertices, pairs oddly with this certificate. -/
theorem pivot {l r : List (TourLoop G s)} {c : TourLoop G s} (h : MinimumBasis (l ++ c::r)) :
    ∃ f, Sym f ∧ c.bit f = true ∧ (∀ d ∈ l ++ r, d.bit f = false) ∧
      ∀ z : TourLoop G s, z.bit f = true → c.len ≤ z.len := by
  have mem := remove_mem l r c
  have simple (d) (m : d ∈ l ++ r) := h.simple d ((mem d).mpr (.inr m))
  have pos := (h.simple c ((mem c).mpr (.inl rfl))).1
  have eq := remove_weight l r c
  have dual : ∃ f, Sym f ∧ c.bit f = true ∧ ∀ d ∈ l ++ r, d.bit f = false := by
    apply Classical.byContradiction
    intro no
    have spans : Spans (l ++ r) := by
      intro z
      apply generates_iff.mpr
      intro f sym v
      apply generates_iff.mp (h.spans z) f sym
      intro d m
      rcases (mem d).mp m with rfl|u
      · exact Bool.eq_false_iff.mpr fun a => no ⟨f,sym,a,v⟩
      · exact v d u
    have := h.best _ simple spans
    omega
  obtain ⟨f,sym,odd,zero⟩ := dual
  refine ⟨f,sym,odd,zero,?_⟩
  intro z o
  obtain ⟨y,p,k,b⟩ := simplify_odd sym z o
  have spans : Spans (y::(l ++ r)) := by
    intro d
    apply generates_iff.mpr
    intro g t v
    obtain ⟨a,u⟩ := List.forall_mem_cons.mp v
    have test := cofactor h.spans sym odd zero t u
    rw [test y,k,Bool.and_true] at a
    rw [test d,a]; rfl
  have := h.best _ (List.forall_mem_cons.mpr ⟨p,simple⟩) spans
  rw [weight] at this
  omega

#print axioms shortest_simple
#print axioms generates_iff
#print axioms minimum_exists
#print axioms pivot
end TourLoop
end Exchange.Seam.Clock
