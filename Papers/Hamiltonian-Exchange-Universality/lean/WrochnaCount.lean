import TwoStack

namespace Exchange.Rewriting.Counter
open FixedCeiling

/- An h-level loop visits all weakly decreasing h-tuples with entries
between 0 and n. This avoids copying a unary input counter h times. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => f (n+1) + total f n

def leaves : Nat → Nat → Nat
  | 0 => fun _ => 1
  | h+1 => total (leaves h)

def scale : Nat → Nat
  | 0 => 1
  | h+1 => 2^(h+1) * scale h

def cost (c : Nat) : Nat → Nat → Nat
  | 0 => fun _ => c+1
  | h+1 => fun n => total (cost c h) n + (n+1) + (n+1)

private theorem mono (h : Nat) {m n : Nat} (le : m ≤ n) : leaves h m ≤ leaves h n := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    cases h with
    | zero => exact Nat.le_refl _
    | succ h => rw [leaves,total]; exact Nat.le_trans ih (Nat.le_add_left _ _)

private theorem last_terms (h m k : Nat) :
    (k+1)*leaves h m ≤ total (leaves h) (m+k) := by
  induction k with
  | zero =>
    rw [Nat.one_mul,Nat.add_zero]
    cases m with
    | zero => exact Nat.le_refl _
    | succ m => rw [total]; exact Nat.le_add_right _ _
  | succ k ih =>
    rw [← Nat.add_assoc,total,Nat.succ_mul,Nat.add_comm _ (leaves h m)]
    exact Nat.add_le_add (mono h (by omega)) ih

theorem lower (h n : Nat) : (n+1)^h ≤ scale h * leaves h n := by
  induction h generalizing n with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    let m := n/2
    have half : (m+1)*leaves h m ≤ total (leaves h) n := by
      have e := last_terms h m (n-m)
      rw [Nat.add_sub_of_le (by unfold m; omega)] at e
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by unfold m; omega)) e
    calc
      _ ≤ (2*(m+1))^(h+1) := Nat.pow_le_pow_left (by unfold m; omega) _
      _ = 2^(h+1)*((m+1)*(m+1)^h) := by
        rw [Nat.mul_pow,Nat.pow_succ (m+1),Nat.mul_comm ((m+1)^h)]
      _ ≤ 2^(h+1)*((m+1)*(scale h * leaves h m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ih m))
      _ = scale (h+1) * ((m+1)*leaves h m) := by
        rw [scale,Nat.mul_assoc,Nat.mul_left_comm (m+1)]
      _ ≤ _ := Nat.mul_le_mul_left _ half

private theorem sum_bound (f : Nat → Nat) (n u : Nat) (h : ∀ i, i ≤ n → f i ≤ u) :
    total f n ≤ (n+1)*u := by
  induction n with
  | zero => rw [total,Nat.one_mul]; exact h _ (Nat.le_refl _)
  | succ n ih =>
    rw [total,Nat.succ_mul,Nat.add_comm _ u]
    exact Nat.add_le_add (h _ (Nat.le_refl _)) (ih (fun i e => h i (by omega)))

theorem cost_bound (c h n : Nat) : cost c h n ≤ (c+1+2*h)*(n+1)^h := by
  induction h generalizing n with
  | zero => simp [cost]
  | succ h ih =>
    let t := c+1+2*h
    have a : total (cost c h) n ≤ t*(n+1)^(h+1) := by
      have e := sum_bound (cost c h) n (t*(n+1)^h) (fun i k =>
        Nat.le_trans (ih i) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) h)))
      rw [Nat.mul_comm (n+1),Nat.mul_assoc] at e
      rw [Nat.pow_succ]
      exact e
    have b : n+1 ≤ (n+1)^(h+1) := by
      have e := Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ h+1 by omega)
      rwa [Nat.pow_one] at e
    rw [show c+1+2*(h+1) = t+2 by unfold t; omega,Nat.add_mul]
    simp only [cost]
    omega

def block (c d : Nat) := (c+3)*scale (d+1)
def padding (c d n : Nat) := block c d * leaves (d+1) n

theorem room (c d n : Nat) : clock c d n + 2 ≤ padding c d n := by
  have h := Nat.mul_le_mul_left (c+3) (lower (d+1) n)
  have p : 0 < (n+1)^(d+1) := Nat.pow_pos (Nat.succ_pos n)
  rw [← Nat.mul_assoc] at h
  refine Nat.le_trans ?_ h
  rw [clock,Nat.add_mul,Nat.add_mul]
  omega

def coefficient (p c d : Nat) := p + c + 2*(d+1) + 5

theorem budget (p c d n : Nat) :
    (p+1) + (n+1) + cost c (d+1) n + 1 ≤ clock (coefficient p c d) d n := by
  have t := cost_bound c (d+1) n
  have l : n+1 ≤ (n+1)^(d+1) := by
    have e := Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ d+1 by omega)
    rwa [Nat.pow_one] at e
  have r := Nat.le_mul_of_pos_right p (show 0 < (n+1)^(d+1) by omega)
  rw [clock,show coefficient p c d+1 = p + 5 + (c+1+2*(d+1)) by unfold coefficient; omega,
    Nat.add_mul,Nat.add_mul p]
  omega

#print axioms room
#print axioms budget
end Exchange.Rewriting.Counter
