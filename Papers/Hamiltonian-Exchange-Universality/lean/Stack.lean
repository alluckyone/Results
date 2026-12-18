import Midpoints

namespace Exchange.Table
variable {V A E : Type}

/-- The two universal tests share one include/skip loop over vertices.
Use actual records for the semantic proof, finite addresses for execution. -/
inductive Test (V : Type) (E : Type := V × V) where
  | roots (x : List E) (rs : List V)
  | cycle (x y : List E)

inductive Job (V : Type) (E : Type := V × V) where
  | search (i : Nat) (x y : List E)
  | mids (i : Nat) (x y chosen rest : List E)
  | roots (x : List E) (chosen rest : List V)
  | cuts (t : Test V E) (chosen rest : List V)
  | edge (x y : List E)

inductive Op (V : Type) (E : Type := V × V) where
  | ret (b : Bool)
  | call (a : Job V E)
  | fork (both : Bool) (a b : Job V E)
  | three (a b c : Job V E)

def Test.load : Test V E → Nat
  | .roots x rs => x.length + rs.length
  | .cycle x y => x.length + y.length

/-- One cell per vertex/edge reference, even if tails could be shared.
Charge the halving index in unary. Tags and scalar registers are separate. -/
def Job.load : Job V E → Nat
  | .search i x y => i + x.length + y.length
  | .mids i x y z r => i + x.length + y.length + z.length + r.length
  | .roots x z r => x.length + z.length + r.length
  | .cuts t z r => t.load + z.length + r.length
  | .edge x y => x.length + y.length

def Op.load : Op V E → Nat
  | .ret _ => 0
  | .call a => a.load
  | .fork _ a b => a.load + b.load
  | .three a b c => a.load + b.load + c.load

def Op.eval (go : Job V E → Option Bool) : Op V E → Option Bool
  | .ret b => some b
  | .call a => go a
  | .fork both a b => (go a).bind fun u => (go b).bind fun v =>
      some (if both then u && v else u || v)
  | .three a b c => (go a).bind fun u => (go b).bind fun v => (go c).bind fun w =>
      some (u && v && w)

variable (G : Table V) (k : Nat) [DecidableEq V]

def test : Test V → List V → Bool
  | .roots x rs => G.wall x rs
  | .cycle x y => G.uncut x y

/-- Only the next instruction and its immediate children are constructed.
In particular there is no list of candidate midpoints or cuts. -/
def dispatch (k : Nat) (vertices : List A) (edges : List E)
    (degree : List E → Bool) (same localMove : List E → List E → Bool)
    (check : Test A E → List A → Bool) : Job A E → Op A E
  | .search 0 x y =>
    if degree x && degree y then
      .three (.roots x [] vertices) (.roots y [] vertices) (.edge x y)
    else .ret false
  | .search (i+1) x y => .call (.mids i x y [] edges)
  | .mids i x y z [] => .fork true (.search i x z) (.search i z y)
  | .mids i x y z (e::es) =>
    .fork false (.mids i x y z es) (.mids i x y (z ++ [e]) es)
  | .roots x rs [] =>
    if rs.length ≤ k then .call (.cuts (.roots x rs) [] vertices) else .ret false
  | .roots x rs (v::vs) =>
    .fork false (.roots x rs vs) (.roots x (rs ++ [v]) vs)
  | .cuts t c [] => .ret (check t c)
  | .cuts t c (v::vs) => .fork true (.cuts t c vs) (.cuts t (c ++ [v]) vs)
  | .edge x y =>
    if same x y then .ret true
    else if localMove x y then .call (.cuts (.cycle x y) [] vertices) else .ret false

def next := dispatch k G.vs G.es G.degree same G.localMove G.test

/-- A job plus a scratch copy for dereferencing, all pending calls, a
filtered incidence row and 32 scalar slots (tags, return bits, cursors,
lengths and budgets). The tables and ceiling are read-only. -/
def frame (j : Job A E) (op : Op A E) := 2*j.load + op.load + G.es.length + 32

/-- Both depth and available stack cells are hard limits. Siblings reuse
the same space after returning a bit; failure is distinct from 'no'. -/
def execute (step : Job A E → Op A E) : Nat → Nat → Job A E → Option Bool
  | 0, _, _ => none
  | fuel+1, cells, j =>
    let op := step j
    let used := G.frame j op
    if used ≤ cells then op.eval (execute step fuel (cells-used)) else none

def run := G.execute (G.next k)
def width (n : Nat) := 21*n+32

structure Computes (n h : Nat) (j : Job V) (P : Prop) : Prop where
  small : j.load ≤ 4*n
  value : ∀ fuel cells, h ≤ fuel → h * width n ≤ cells →
    ∃ b, G.run k fuel cells j = some b ∧ (b = true ↔ P)

namespace Computes
variable {G k} {j a b c : Job V} {n h l : Nat} {P Q R : Prop}

theorem weaken (r : G.Computes k n h j P) (le : h ≤ l) : G.Computes k n l j P :=
  ⟨r.small,fun fuel cells f s => r.value fuel cells (Nat.le_trans le f)
    (Nat.le_trans (Nat.mul_le_mul_right _ le) s)⟩

theorem iff (r : G.Computes k n h j P) (e : P ↔ Q) : G.Computes k n h j Q := propext e ▸ r

private theorem unfold_run (size : G.es.length ≤ n) (small : j.load ≤ 4*n)
    {op} (step : G.next k j = op) (kids : op.load ≤ 12*n) {fuel cells}
    (f : h+1 ≤ fuel) (s : (h+1)*width n ≤ cells) :
    ∃ t u, h ≤ t ∧ h*width n ≤ u ∧ G.run k fuel cells j = op.eval (G.run k t u) := by
  have w : G.frame j op ≤ width n := by unfold frame width; omega
  rw [Nat.succ_mul] at s
  cases fuel with
  | zero => omega
  | succ t =>
    refine ⟨t,cells - G.frame j op,by omega,by omega,?_⟩
    simp only [run,execute,step,if_pos (show G.frame j op ≤ cells by omega)]

theorem ret (size : G.es.length ≤ n) (small : j.load ≤ 4*n)
    {v} (step : G.next k j = .ret v) (p : v = true ↔ P) : G.Computes k n (h+1) j P := by
  refine ⟨small,fun _ _ f s => ?_⟩
  obtain ⟨_,_,_,_,r⟩ := unfold_run size small step (Nat.zero_le _) f s
  exact ⟨v,r,p⟩

theorem call (size : G.es.length ≤ n) (small : j.load ≤ 4*n)
    (step : G.next k j = .call a) (r : G.Computes k n h a P) :
    G.Computes k n (h+1) j P := by
  refine ⟨small,fun _ _ f s => ?_⟩
  have load : (Op.call a).load ≤ 12*n := by have := r.small; rw [Op.load]; omega
  obtain ⟨t,u,f',s',eq⟩ := unfold_run size small step load f s
  rw [eq,Op.eval]; exact r.value t u f' s'

theorem fork (size : G.es.length ≤ n) (small : j.load ≤ 4*n) {both}
    (step : G.next k j = .fork both a b) (r : G.Computes k n h a P)
    (t : G.Computes k n h b Q) :
    G.Computes k n (h+1) j (if both then P ∧ Q else P ∨ Q) := by
  refine ⟨small,fun _ _ f s => ?_⟩
  have load : (Op.fork both a b).load ≤ 12*n := by
    have := r.small; have := t.small; rw [Op.load]; omega
  obtain ⟨i,u,f',s',eq⟩ := unfold_run size small step load f s
  obtain ⟨x,hx,m⟩ := r.value i u f' s'
  obtain ⟨y,hy,l⟩ := t.value i u f' s'
  rw [eq,Op.eval,hx,Option.some_bind,hy,Option.some_bind]
  exact ⟨_,rfl,by cases both <;> simp [m,l]⟩

theorem three (size : G.es.length ≤ n) (small : j.load ≤ 4*n)
    (step : G.next k j = .three a b c) (r : G.Computes k n h a P)
    (t : G.Computes k n h b Q) (u : G.Computes k n h c R) :
    G.Computes k n (h+1) j (P ∧ Q ∧ R) := by
  refine ⟨small,fun _ _ f s => ?_⟩
  have load : (Op.three a b c).load ≤ 12*n := by
    have := r.small; have := t.small; have := u.small; rw [Op.load]; omega
  obtain ⟨i,w,f',s',eq⟩ := unfold_run size small step load f s
  obtain ⟨x,hx,m⟩ := r.value i w f' s'
  obtain ⟨y,hy,l⟩ := t.value i w f' s'
  obtain ⟨z,hz,g⟩ := u.value i w f' s'
  rw [eq,Op.eval,hx,Option.some_bind,hy,Option.some_bind,hz,Option.some_bind]
  exact ⟨_,rfl,by simp [m,l,g,and_assoc]⟩

end Computes

#print axioms Computes.fork
#print axioms Computes.three
end Exchange.Table
