import ToeplitzDiamond

namespace Toeplitz

def Chain {α : Type} (R : α → α → Prop) (l : List α) : Prop :=
  ∀ (i : Nat) (hi : i+1<l.length), R l[i] l[i+1]

theorem chain_append {α : Type} {R : α → α → Prop} {l r : List α} {p q : α}
    (hl : Chain R l) (hr : Chain R r) (ep : l.getLast? = some p) (eq : r.head? = some q)
    (he : R p q) : Chain R (l++r) := by
  intro i hi
  have len : i+1<l.length+r.length := by simpa only [List.length_append] using hi
  by_cases H : i+1<l.length
  · rw [List.getElem_append_left (by omega : i<l.length), List.getElem_append_left H]
    exact hl i H
  · by_cases I : i<l.length
    · have E : i=l.length-1 := by omega
      have J : i+1-l.length=0 := by omega
      have hri : 0<r.length := by omega
      rw [List.getElem_append_left I, List.getElem_append_right (by omega : l.length≤i+1)]
      rw [List.getLast?_eq_getElem?,← E,List.getElem?_eq_getElem I,Option.some.injEq] at ep
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hri,Option.some.injEq] at eq
      simpa only [J,ep,eq] using he
    · have H1 : l.length≤i := by omega
      have H2 : l.length≤i+1 := by omega
      have J : i+1-l.length = (i-l.length)+1 := by omega
      have K : (i-l.length)+1 < r.length := by omega
      have HH := hr (i-l.length) K
      rw [List.getElem_append_right H1,List.getElem_append_right H2]
      exact (by simpa only [J] using HH)

theorem chain_reverse {α : Type} {R : α → α → Prop} {l : List α}
    (sym : ∀ p q, R p q → R q p) (h : Chain R l) : Chain R l.reverse := by
  intro i hi
  rw [List.getElem_reverse,List.getElem_reverse]
  rw [List.length_reverse] at hi
  have J : l.length-1-(i+1)+1=l.length-1-i := by omega
  have K := h (l.length-1-(i+1)) (by omega)
  apply sym
  simpa only [J] using K

theorem chain_map {α β : Type} (R : α → α → Prop) (S : β → β → Prop)
    (f : α → β) (l : List α) (h : Chain R l)
    (m : ∀ p q, p ∈ l → q ∈ l → R p q → S (f p) (f q)) :
    Chain S (l.map f) := by
  intro i hi
  have H : i+1<l.length := by simpa only [List.length_map] using hi
  rw [List.getElem_map,List.getElem_map]
  exact m _ _ (List.getElem_mem _) (List.getElem_mem _) (h i H)

theorem head_map {α β : Type} (f : α → β) (l : List α) (p : α)
    (h : l.head?=some p) : (l.map f).head?=some (f p) := by
  obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.1 h
  rfl

theorem last_map {α β : Type} (f : α → β) (l : List α) (p : α)
    (h : l.getLast?=some p) : (l.map f).getLast?=some (f p) := by
  obtain ⟨r,rfl⟩ := List.getLast?_eq_some_iff.1 h
  simp [List.map_append,List.getLast?_append]

theorem nodup_reverse {α : Type} (l : List α) (h : l.Nodup) : l.reverse.Nodup := by
  exact List.pairwise_reverse.2 (h.imp fun h' e => h' e.symm)

theorem nodup_map_on {α β : Type} (f : α → β) (l : List α) (h : l.Nodup)
    (inj : ∀ x y, x ∈ l → y ∈ l → f x=f y → x=y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, ih hl (fun p q hp hq => inj p q (List.mem_cons_of_mem _ hp)
      (List.mem_cons_of_mem _ hq))⟩
    intro hm
    obtain ⟨y,hy,E⟩ := List.mem_map.1 hm
    have W := inj y x (List.mem_cons_of_mem _ hy) (List.mem_cons_self ..) E
    exact hx (W ▸ hy)

structure PathCert (p q : Grid) (S : Grid → Prop) where
  nodes : List Grid
  first : nodes.head?=some p
  last : nodes.getLast?=some q
  adjacent : Chain Diag nodes
  noRepeat : nodes.Nodup
  exactly : ∀ w, w ∈ nodes ↔ S w

def PathCert.reverse {p q : Grid} {S : Grid → Prop} (h : PathCert p q S) :
    PathCert q p S where
  nodes := h.nodes.reverse
  first := List.head?_reverse.trans h.last
  last := List.getLast?_reverse.trans h.first
  adjacent := chain_reverse (fun _ _ => diag_symm) h.adjacent
  noRepeat := nodup_reverse _ h.noRepeat
  exactly := fun x => List.mem_reverse.trans (h.exactly x)

def PathCert.join {p q r s : Grid} {P Q : Grid → Prop}
    (L : PathCert p q P) (R : PathCert r s Q) (he : Diag q r)
    (hd : ∀ w, P w → ¬ Q w) : PathCert p s (fun w => P w ∨ Q w) where
  nodes := L.nodes++R.nodes
  first := by simp [List.head?_append,L.first]
  last := by simp [List.getLast?_append,R.last]
  adjacent := chain_append L.adjacent R.adjacent L.last R.first he
  noRepeat := List.pairwise_append.2 ⟨L.noRepeat,R.noRepeat,fun x hx y hy E =>
    hd y ((L.exactly y).1 (E ▸ hx)) ((R.exactly y).1 hy)⟩
  exactly := by intro w; simp only [List.mem_append,L.exactly,R.exactly]

def PathCert.restrict {p q : Grid} {P Q : Grid → Prop} (L : PathCert p q P)
    (h : ∀ w, P w ↔ Q w) : PathCert p q Q :=
  ⟨L.nodes,L.first,L.last,L.adjacent,L.noRepeat,fun w => (L.exactly w).trans (h w)⟩

def track (f : Nat → Grid) (lo hi : Nat) : List Grid :=
  (List.range' lo (hi+1-lo)).map f

def trackCert (f : Nat → Grid) (lo hi : Nat) (hle : lo≤hi)
    (hi' : ∀ i j, f i = f j → i=j)
    (hc : ∀ i, lo≤i → i<hi → Diag (f i) (f (i+1))) :
    PathCert (f lo) (f hi) (fun w => ∃ i, lo≤i ∧ i≤hi ∧ f i=w) where
  nodes := track f lo hi
  first := by
    apply head_map
    have H : 0<(List.range' lo (hi+1-lo)).length := by rw [List.length_range']; omega
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem H,List.getElem_range']
    simp
  last := by
    apply last_map
    rw [List.getLast?_eq_getElem?]
    have H : (List.range' lo (hi+1-lo)).length-1 < (List.range' lo (hi+1-lo)).length := by
      rw [List.length_range']; omega
    rw [List.getElem?_eq_getElem H,List.getElem_range',List.length_range',Nat.one_mul,Option.some.injEq]
    congr 1
    omega
  adjacent := by
    intro i h
    simp only [track,List.length_map,List.length_range'] at h
    unfold track
    rw [List.getElem_map,List.getElem_map,List.getElem_range',List.getElem_range',Nat.one_mul,Nat.one_mul]
    have H := hc (lo+i) (by omega) (by omega)
    simpa only [Nat.add_assoc] using H
  noRepeat := nodup_map_on f _ (List.nodup_range' 1) (fun i j _ _ => hi' i j)
  exactly := by
    intro w
    simp only [track,List.mem_map,in_segment]
    constructor
    · rintro ⟨i,⟨L,U⟩,rfl⟩; exact ⟨i,L,by omega,rfl⟩
    · rintro ⟨i,L,U,rfl⟩; exact ⟨i,⟨L,by omega⟩,rfl⟩

end Toeplitz
