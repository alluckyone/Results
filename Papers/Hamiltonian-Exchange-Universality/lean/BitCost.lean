import BitPairs
import BitControl

namespace Exchange.FixedCeiling.BitMachine

inductive Poly where
  | var
  | val (n : Nat)
  | add (f g : Poly)
  | mul (f g : Poly)

namespace Poly
def eval : Poly → Nat → Nat
  | .var, n => n
  | .val k, _ => k
  | .add f g, n => f.eval n + g.eval n
  | .mul f g, n => f.eval n * g.eval n

theorem mono (p : Poly) {a b} (le : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p with
  | var => exact le
  | val => exact Nat.le_refl _
  | add _ _ f g => exact Nat.add_le_add f g
  | mul _ _ f g => exact Nat.mul_le_mul f g

def sub (x : Poly) : Poly → Poly
  | .var => x
  | .val k => .val k
  | .add f g => .add (sub x f) (sub x g)
  | .mul f g => .mul (sub x f) (sub x g)

theorem subst (x p : Poly) (n) : (sub x p).eval n = p.eval (x.eval n) := by
  induction p <;> simp_all [sub,eval]

theorem power (p : Poly) : ∃ c d : Nat, ∀ n, p.eval n ≤ c*(n+1)^d := by
  induction p with
  | var => exact ⟨1,1,by simp [eval]⟩
  | val k => exact ⟨k,0,by simp [eval]⟩
  | add _ _ f g =>
    obtain ⟨a,b,h⟩ := f
    obtain ⟨c,d,r⟩ := g
    refine ⟨a+c,b+d,fun n => ?_⟩
    rw [eval,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (h n) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
      (Nat.le_trans (r n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
  | mul _ _ f g =>
    obtain ⟨a,b,h⟩ := f
    obtain ⟨c,d,r⟩ := g
    refine ⟨a*c,b+d,fun n => ?_⟩
    rw [eval,Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (h n) (r n)

theorem clocked (p : Poly) : ∃ c d, ∀ n, p.eval n ≤ clock c d n := by
  obtain ⟨a,b,h⟩ := p.power
  exact ⟨a,b,fun n => Nat.le_trans (h n) (Nat.mul_le_mul (Nat.le_succ a)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ b)))⟩
end Poly

variable {I J : Type} {e x y z : I → Word} {a b : I → Nat}

/-- The index may include proofs or intermediate values. Only the bits
of `e i` are on the tape; the same code and polynomial serve every `i`. -/
def Small (e : I → Word) (a : I → Nat) := ∃ p : Poly, ∀ i, a i ≤ p.eval (e i).length
def Time (e y : I → Word) :=
  ∃ p : Code, ∃ t, Small e t ∧ ∀ i l, Fast p (l,bits (e i)) (l,bits (y i)) (t i)
def Space (e y : I → Word) :=
  ∃ p : Code, ∃ s, Small e s ∧ ∀ i (l : Tape), ∃ t,
    Run (l.length + s i) p (l,bits (e i)) (l,bits (y i)) t

namespace Small
theorem input (e : I → Word) : Small e (fun i => (e i).length) := ⟨.var,fun _ => Nat.le_refl _⟩
theorem const (e : I → Word) (n : Nat) : Small e (fun _ => n) := ⟨.val n,fun _ => Nat.le_refl _⟩
theorem le (pa : Small e a) (h : ∀ i, b i ≤ a i) : Small e b := by
  obtain ⟨p,m⟩ := pa
  exact ⟨p,fun i => Nat.le_trans (h i) (m i)⟩
theorem add (pa : Small e a) (pb : Small e b) : Small e (fun i => a i + b i) := by
  obtain ⟨p,m⟩ := pa
  obtain ⟨q,n⟩ := pb
  exact ⟨.add p q,fun i => Nat.add_le_add (m i) (n i)⟩
theorem mul (pa : Small e a) (pb : Small e b) : Small e (fun i => a i * b i) := by
  obtain ⟨p,m⟩ := pa
  obtain ⟨q,n⟩ := pb
  exact ⟨.mul p q,fun i => Nat.mul_le_mul (m i) (n i)⟩
theorem bind (h : Small e a) (p : Poly) : Small e (fun i => p.eval (a i)) := by
  obtain ⟨q,b⟩ := h
  exact ⟨q.sub p,fun i => by rw [Poly.subst]; exact p.mono (b i)⟩
theorem trans (h : Small e (fun i => (x i).length)) (m : Small x a) : Small e a := by
  obtain ⟨p,b⟩ := m
  exact (h.bind p).le b
theorem pull (h : Small e a) (f : J → I) : Small (fun j => e (f j)) (fun j => a (f j)) := by
  obtain ⟨p,b⟩ := h
  exact ⟨p,fun j => b (f j)⟩
end Small

namespace Time

theorem size (h : Time e x) : Small e (fun i => (x i).length) := by
  obtain ⟨p,t,c,r⟩ := h
  apply ((Small.input e).add c).le
  intro i
  simpa [cells] using (r i []).size

theorem poly (h : Time e x) : ∃ p : Code, ∃ q : Poly, ∀ i l,
    Fast p (l,bits (e i)) (l,bits (x i)) (q.eval (e i).length) := by
  obtain ⟨p,t,⟨q,b⟩,r⟩ := h
  exact ⟨p,q,fun i l => (r i l).weaken (b i)⟩

theorem space (h : Time e x) : Space e x := by
  obtain ⟨p,t,c,r⟩ := h
  refine ⟨p,_,(Small.input e).add c,fun i l => ?_⟩
  obtain ⟨d,_,s⟩ := r i l
  exact ⟨d,s.weaken (by simp [cells,Nat.add_assoc])⟩

theorem id (e : I → Word) : Time e e :=
  ⟨edit .stay .stay,_,Small.const _ 1,fun _ _ => .step rfl (Nat.le_succ _)⟩

theorem pull (h : Time e x) (f : J → I) : Time (fun j => e (f j)) (fun j => x (f j)) := by
  obtain ⟨p,t,c,r⟩ := h
  exact ⟨p,_,c.pull f,fun j => r (f j)⟩

theorem eq (h : Time e x) (a : ∀ i, x i = y i) : Time e y := funext a ▸ h

theorem trans (h : Time e x) (g : Time x y) : Time e y := by
  have sz := h.size
  obtain ⟨p,t,c,r⟩ := h
  obtain ⟨q,u,d,s⟩ := g
  exact ⟨p ;; q,_,c.add (sz.trans d),fun i l => (r i l).seq (s i l)⟩

theorem const (e : I → Word) (v : Word) : Time e (fun _ => v) := by
  obtain ⟨p,h⟩ := constant_run v
  exact ⟨p,_,(((Small.const e 2).mul (.input e)).add (.const e 1)).add (.const e v.length),
    fun i l => h l (e i)⟩

private theorem both (a : Time e x) (b : Time e y) (finish : Code) (op : Word → Word → Word)
    (run : ∀ l v w, Fast finish (saved v l,bits w) (l,bits (op v w)) (3*v.length+3)) :
    Time e (fun i => op (x i) (y i)) := by
  have sz := a.size
  obtain ⟨p,t,pt,pr⟩ := a
  obtain ⟨q,u,qt,qr⟩ := b
  have n := Small.input e
  have two := Small.const e 2
  have four := Small.const e 4
  have three := Small.const e 3
  have dup := ((n.mul ((four.mul n).add (.const _ 11))).add (two.mul n)).add (.const _ 6)
  have swap := ((sz.mul ((four.mul (n.add sz)).add (.const _ 11))).add (two.mul n)).add three
  exact ⟨copy ;; p ;; exchange ;; q ;; finish,_,
    dup.add (pt.add (swap.add (qt.add (((Small.const e 3).mul sz).add three)))),
    fun i l => (copy_run l (e i)).seq ((pr i _).seq ((exchange_run l (e i) (x i)).seq
      ((qr i _).seq (run l (x i) (y i)))))⟩

theorem pair (a : Time e x) (b : Time e y) : Time e (fun i => pack (x i) (y i)) :=
  both a b combine pack combine_run

theorem cat (a : Time e x) (b : Time e y) : Time e (fun i => x i ++ y i) :=
  both a b append (· ++ ·) append_run

theorem fst (h : Time e (fun i => pack (x i) (y i))) : Time e x :=
  h.trans ⟨first,_,((Small.const _ 6).mul (.input _)).add (.const _ 6),
    fun i l => first_run l (x i) (y i)⟩

theorem snd (h : Time e (fun i => pack (x i) (y i))) : Time e y :=
  h.trans ⟨second,_,((Small.const _ 3).mul (.input _)).add (.const _ 2),
    fun i l => second_run l (x i) (y i)⟩

theorem machine (h : Time e x) : ∃ p : Code, ∃ c d, ∀ i, ∃ t,
    t+1 ≤ clock c d (e i).length ∧
    p.machine.Trace (clock c d (e i).length) (p.machine.start (e i)) (p.output (x i)) t ∧
    p.machine.step (p.output (x i)) = .inl (data (bits (x i)).head?) := by
  obtain ⟨p,q,r⟩ := h.poly
  obtain ⟨c,d,b⟩ := q.clocked
  refine ⟨p,2*c+1,d,fun i => ?_⟩
  obtain ⟨t,ht,rt⟩ := (r i []).weaken (b _)
  have cap : clock (2*c+1) d (e i).length = 2*clock c d (e i).length := by
    rw [clock,clock,show 2*c+1+1 = 2*(c+1) by omega,Nat.mul_assoc]
  have := input_le_clock c d (e i).length
  exact ⟨t,by omega,compiled (rt.weaken (by simp only [cells,bit_len,List.length_nil]; omega)),exit ..⟩
end Time

namespace Space

theorem size (h : Space e x) : Small e (fun i => (x i).length) := by
  obtain ⟨p,s,c,r⟩ := h
  apply c.le
  intro i
  obtain ⟨_,a⟩ := r i []
  simpa [cells] using a.size.2

theorem trans (h : Space e x) (g : Space x y) : Space e y := by
  have sz := h.size
  obtain ⟨p,t,c,r⟩ := h
  obtain ⟨q,u,d,s⟩ := g
  refine ⟨p ;; q,_,c.add (sz.trans d),fun i l => ?_⟩
  obtain ⟨a,f⟩ := r i l
  obtain ⟨b,g⟩ := s i l
  exact ⟨_,.seq (f.weaken (by omega)) (g.weaken (by omega))⟩

theorem decide (x : Word → Word) (h : Space (fun i => i) x) (L : Language)
    (e : ∀ i, data (bits (x i)).head? = true ↔ L i) : StackPSpace L := by
  obtain ⟨p,s,⟨q,b⟩,r⟩ := h
  obtain ⟨c,d,a⟩ := q.clocked
  refine ⟨p.machine,c,d,fun i => ⟨_,?_,e i⟩⟩
  obtain ⟨_,f⟩ := r i []
  apply (compiled (f.weaken ?_)).halts (exit ..)
  simpa using Nat.le_trans (b i) (a _)

end Space
#print axioms Time.pair
#print axioms Time.machine
#print axioms Space.decide
end Exchange.FixedCeiling.BitMachine
