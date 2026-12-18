import Walk

namespace Exchange.Words

abbrev Bits (ι σ : Type) := ι × σ → Bool
variable {ι σ : Type} {P : (ι → σ) → Prop} {s t : ι → σ} {b c d : Bits ι σ}

def Reads (b : Bits ι σ) (s : ι → σ) := ∀ i, b (i,s i) = true

def Valid (P : (ι → σ) → Prop) (b : Bits ι σ) :=
  (∀ i, ∃ a, b (i,a) = true) ∧ ∀ s, Reads b s → P s

def Legal (E : ι → ι → Prop) (H : σ → σ → Prop) (s : ι → σ) :=
  ∀ i j, E i j → H (s i) (s j)

/-- `E` may be the directed consecutive pairs of positions, or any
loopless constraint graph. H itself may have loops. -/
theorem site_clauses (E : ι → ι → Prop) (H : σ → σ → Prop)
    (distinct : ∀ i j, E i j → i ≠ j) (b : Bits ι σ) :
    Valid (Legal E H) b ↔ (∀ i, ∃ a, b (i,a) = true) ∧
      ∀ i j, E i j → ∀ a z, b (i,a) = true → b (j,z) = true → H a z := by
  classical
  constructor
  · rintro ⟨h,p⟩
    refine ⟨h,fun i j e a z ha hz => ?_⟩
    let s (k : ι) := if k = i then a else if k = j then z else Classical.choose (h k)
    have r : Reads b s := by
      intro k; unfold s
      split
      · subst k; exact ha
      · split
        · subst k; exact hz
        · exact Classical.choose_spec (h k)
    simpa [s,Ne.symm (distinct i j e)] using p s r i j e
  · rintro ⟨h,p⟩
    exact ⟨h,fun s r i j e => p i j e _ _ (r i) (r j)⟩

/- A move is free in the direction that adds a letter and costs at
most one in the other. Keeping both directions avoids a cardinality
potential on the alphabet. -/
private def Transfer (P : (ι → σ) → Prop) (b c : Bits ι σ) (k : Nat) :=
  ∀ s, Reads b s → ∃ t d, Reads c t ∧ Walk P One s t d ∧ d ≤ k

private theorem free (h : Valid P b) (sub : ∀ i, b i = true → c i = true) :
    Transfer P b c 0 :=
  fun s r => ⟨s,0,fun i => sub _ (r i),.nil (h.2 _ r),Nat.le_refl _⟩

private theorem repair (h : Valid P b) (g : Valid P c) (r : One b c) :
    Transfer P b c 1 := by
  classical
  obtain ⟨⟨i,a⟩,_,same⟩ := r
  intro s read
  obtain ⟨x,hx⟩ := g.1 i
  let t (j : ι) := if j = i then x else s j
  have next : Reads c t := by
    intro j
    by_cases e : j = i
    · subst j; simpa [t] using hx
    · simp only [t,if_neg e,← same (j,s j) (by simp [e]),read j]
  rcases One.or_eq (f := s) (g := t) i (by intro j hj; simp [t,hj]) with eq | step
  · exact ⟨s,0,eq.symm ▸ next,.nil (h.2 _ read),by decide⟩
  · exact ⟨t,1,next,.single (h.2 _ read) step (g.2 _ next),Nat.le_refl _⟩

private theorem compose {i j : Nat} (u : Transfer P b c i) (v : Transfer P c d j) :
    Transfer P b d (i+j) := by
  intro s r
  obtain ⟨t,m,h,p,f⟩ := u s r
  obtain ⟨z,n,l,q,g⟩ := v t h
  exact ⟨z,m+n,l,p.append q,by omega⟩

private theorem both {n : Nat} (w : Walk (Valid P) One b c n) :
    ∃ i j, Transfer P b c i ∧ Transfer P c b j ∧ i+j=n := by
  induction w with
  | nil h => exact ⟨0,0,free h (fun _ => id),free h (fun _ => id),rfl⟩
  | @cons x y z n h r t ih =>
    obtain ⟨i,j,u,v,e⟩ := ih
    obtain ⟨k,d,a⟩ := r
    have r' : One x y := ⟨k,d,a⟩
    cases hv : x k with
    | false =>
      have sub : ∀ l, x l = true → y l = true := by
        intro l m
        by_cases eq : l = k
        · subst l; simp [hv] at m
        · exact (a l eq).symm.trans m
      exact ⟨_,_,compose (free h sub) u,compose v (repair t.start h r'.symm),by omega⟩
    | true =>
      have sub : ∀ l, y l = true → x l = true := by
        intro l m
        by_cases eq : l = k
        · exact eq.symm ▸ hv
        · exact (a l eq).trans m
      exact ⟨_,_,compose (repair h t.start r') u,compose v (free t.start sub),by omega⟩

variable [DecidableEq σ]

def hat (s : ι → σ) : Bits ι σ := fun (i,a) => decide (a = s i)

theorem read_hat : Reads (hat s) t ↔ t = s := by
  simp [Reads,hat,funext_iff]

theorem singleton (p : P s) : Valid P (hat s) :=
  ⟨fun i => ⟨s i,by simp [hat]⟩,fun _ r => (read_hat.mp r).symm ▸ p⟩

def widen (s t : ι → σ) : Bits ι σ := fun k => hat s k || hat t k

private theorem add_letter (r : One s t) : One (hat s) (widen s t) := by
  obtain ⟨i,d,a⟩ := r
  refine ⟨(i,t i),by simp [widen,hat,Ne.symm d],?_⟩
  rintro ⟨j,x⟩ h
  by_cases e : j = i
  · subst j; simp [widen,hat,show x ≠ t i from fun p => h (by rw [p])]
  · simp [widen,hat,a _ e]

theorem widened (p : P s) (q : P t) (r : One s t) : Valid P (widen s t) := by
  obtain ⟨i,_,a⟩ := r
  refine ⟨fun j => ⟨s j,by simp [widen,hat]⟩,fun z h => ?_⟩
  have g (j : ι) : z j = s j ∨ z j = t j := by simpa [widen,hat] using h j
  rcases g i with e | e
  · have eq : z = s := by
      funext j; by_cases d : j = i
      · exact d.symm ▸ e
      · simpa [a j d] using g j
    exact eq.symm ▸ p
  · have eq : z = t := by
      funext j; by_cases d : j = i
      · exact d.symm ▸ e
      · simpa [a j d] using g j
    exact eq.symm ▸ q

theorem twice {n : Nat} (w : Walk P One s t n) :
    Walk (Valid P) One (hat s) (hat t) (2*n) := by
  induction w with
  | nil p => exact .nil (singleton p)
  | @cons x y z n h r t ih =>
    have cross : widen x y = widen y x := funext fun _ => Bool.or_comm _ _
    rw [Nat.mul_succ]
    exact .cons (singleton h) (add_letter r) (.cons (widened h t.start r)
      (by rw [cross]; exact (add_letter r.symm).symm) ih)

theorem project {n : Nat} (w : Walk (Valid P) One (hat s) (hat t) n) :
    ∃ k, Walk P One s t k ∧ 2*k ≤ n := by
  obtain ⟨i,j,u,v,h⟩ := both w
  by_cases e : i ≤ j
  · obtain ⟨z,k,r,p,b⟩ := u s (read_hat.mpr rfl)
    obtain rfl := read_hat.mp r
    exact ⟨k,p,by omega⟩
  · obtain ⟨z,k,r,p,b⟩ := v t (read_hat.mpr rfl)
    obtain rfl := read_hat.mp r
    exact ⟨k,p.reverse One.symm,by omega⟩

theorem bit_distance (m : Nat) :
    Within (Valid P) One (hat s) (hat t) m ↔ ∃ k, Walk P One s t k ∧ 2*k ≤ m := by
  constructor
  · rintro ⟨_,w,h⟩
    obtain ⟨k,p,b⟩ := project w
    exact ⟨k,p,Nat.le_trans b h⟩
  · rintro ⟨_,p,b⟩
    exact ⟨_,twice p,b⟩

#print axioms site_clauses
#print axioms bit_distance

end Exchange.Words
