import ToeplitzLater

namespace Toeplitz

inductive ConnectedBy (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl (x : Nat) : ConnectedBy R x x
  | edge {x y} : R x y → ConnectedBy R x y
  | trans {x y z} : ConnectedBy R x y → ConnectedBy R y z → ConnectedBy R x z

theorem getElem_inj {α : Type} {l : List α} (h : l.Nodup) {i j : Nat}
    (hi : i<l.length) (hj : j<l.length) (E : l[i]=l[j]) : i=j := by
  have K := List.pairwise_iff_getElem.1 h
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · exact False.elim (K i j hi hj lt E)
  · rfl
  · exact False.elim (K j i hj hi lt E.symm)

theorem bounded_max {α : Type} (score : α → Nat) (P : α → Prop) (N : Nat)
    (hN : ∀ x, P x → score x ≤ N) (hex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → score y≤score x := by
  induction N with
  | zero =>
    obtain ⟨x,hx⟩ := hex
    exact ⟨x,hx,fun y hy => Nat.le_trans (hN y hy) (Nat.zero_le _)⟩
  | succ N ih =>
    by_cases H : ∃ x, P x ∧ score x = N+1
    · obtain ⟨x,hx,E⟩ := H
      exact ⟨x,hx,fun y hy => E ▸ hN y hy⟩
    · have K (x : α) (hx : P x) : score x≤N := by
        have A := hN x hx
        by_cases E : score x=N+1
        · exact False.elim (H ⟨x,hx,E⟩)
        · omega
      exact ih K

/-- Kernel-checked gluing principle: a spanning connected simple subgraph of
degree two is a Hamiltonian cycle in the original consecutive-jump graph. -/
theorem connected_degree_two_cycle (a n : Nat) (hn : 3≤n) (R : Nat → Nat → Prop)
    (hAdj : ∀ x y, R x y → Adj a x y)
    (noLoop : ∀ x, ¬ R x x)
    (symm : ∀ x y, R x y → R y x)
    (deg : ∀ x, x<n → ∃ y z, y<n ∧ z<n ∧ y≠z ∧ ∀ w, R x w ↔ w=y ∨ w=z)
    (conn : ∀ x y, x<n → y<n → ConnectedBy R x y) : Hamiltonian a n := by
  let OK := fun l : List Nat => l≠[] ∧ l.Nodup ∧ l ⊆ List.range n ∧ Chain R l
  have ex : ∃ l, OK l := ⟨[0],by
    refine ⟨by simp,by simp,?_,?_⟩
    · intro x hx; simp only [List.mem_singleton] at hx
      subst x; exact List.mem_range.2 (by omega)
    · intro i hi; simp at hi⟩
  obtain ⟨l,⟨ne,hd,hr,hch⟩,max'⟩ := bounded_max List.length OK n
    (fun t ht => by simpa only [List.length_range] using len_le_of_nodup_subset t _ ht.2.1 ht.2.2.1) ex
  have pos : 0<l.length := List.length_pos_iff.2 ne
  let last := getElem l (l.length-1) (by omega)
  let first := l[0]
  have lastH : l.getLast?=some last := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega : l.length-1<l.length)]
  have firstH : l.head?=some first := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem pos]
  have valid (i : Nat) (h : i<l.length) : l[i]<n := List.mem_range.1 (hr (List.getElem_mem h))
  have sat (x : Nat) (h : R last x) : x ∈ l := by
    by_cases hnot : x∈l
    · exact hnot
    · have hxn : x<n := by
        obtain ⟨y,z,hy,hz,_,H⟩ := deg last (valid _ (by omega))
        exact ((H x).1 h).elim (fun E => E ▸ hy) (fun E => E ▸ hz)
      have hd' : (l++[x]).Nodup := List.pairwise_append.2 ⟨hd,by simp, by
        intro y hy z hz E
        simp only [List.mem_singleton] at hz
        exact hnot ((E.trans hz) ▸ hy)⟩
      have hr' : l++[x] ⊆ List.range n := by
        intro y hy
        rcases List.mem_append.1 hy with H|H
        · exact hr H
        · simp only [List.mem_singleton] at H
          exact List.mem_range.2 (H ▸ hxn)
      have ch' := chain_append hch (show Chain R [x] from by intro i hi; simp at hi)
        lastH (show [x].head?=some x from rfl) h
      have L := max' (l++[x]) ⟨by simp,hd',hr',ch'⟩
      simp at L
      omega
  have neigh (i : Nat) (hi : i<l.length) (x y z : Nat) (E : y≠z)
      (hy : R l[i] y) (hz : R l[i] z) (hx : R l[i] x) :
      x=y ∨ x=z := by
    obtain ⟨u,v,_,_,hne,H⟩ := deg l[i] (valid i hi)
    have hx' := (H x).1 hx
    rcases (H y).1 hy with rfl|rfl <;> rcases (H z).1 hz with rfl|rfl
    · exact False.elim (E rfl)
    · exact hx'
    · exact hx'.symm
    · exact False.elim (E rfl)
  have ni (i : Nat) (i0 : 0<i) (i1 : i+1<l.length) (x : Nat)
      (hrx : R l[i] x) : x=l[i-1] ∨ x=l[i+1] := by
    have E : i-1+1=i := by omega
    have P := hch (i-1) (by omega)
    have Q := hch i i1
    have H : R l[i] l[i-1] := by apply symm; simpa only [E] using P
    exact neigh i (by omega) x l[i-1] l[i+1] (by
      intro hh
      have eq := getElem_inj hd (by omega : i-1<l.length) i1 hh
      omega) H Q hrx
  have two : 2≤l.length := by
    by_cases E : l.length=1
    · obtain ⟨y,z,_,_,_,H⟩ := deg last (valid _ (by omega))
      have Y := (H y).2 (Or.inl rfl)
      obtain ⟨j,hj,F⟩ := List.mem_iff_getElem.1 (sat y Y)
      have J : j=l.length-1 := by omega
      subst j
      exact False.elim (noLoop y (F ▸ Y))
    · omega
  have pr : l.length-2+1=l.length-1 := by omega
  let prev := getElem l (l.length-2) (by omega)
  have prevEdge : R last prev := by
    have Q := hch (l.length-2) (by omega)
    apply symm
    simpa only [pr,last,prev] using Q
  have pick : ∃ z, z≠prev ∧ R last z := by
    obtain ⟨y,z,_,_,E,H⟩ := deg last (valid _ (by omega))
    by_cases G : prev=y
    · exact ⟨z,fun J => E (G.symm.trans J.symm),(H z).2 (Or.inr rfl)⟩
    · exact ⟨y,Ne.symm G,(H y).2 (Or.inl rfl)⟩
  obtain ⟨z,zne,Z⟩ := pick
  obtain ⟨j,hj,F⟩ := List.mem_iff_getElem.1 (sat z Z)
  have jb : j<l.length-2 := by
    by_cases E : j=l.length-1
    · subst j; exact False.elim (noLoop z (F ▸ Z))
    · by_cases G : j=l.length-2
      · subst j; exact False.elim (zne F.symm)
      · omega
  have j0 : j=0 := by
    by_cases E : j=0
    · exact E
    · have H : R l[j] last := by rw [F]; exact symm _ _ Z
      rcases ni j (by omega) (by omega) last H with U|V
      · have J := getElem_inj hd (by omega : l.length-1<l.length)
          (by omega : j-1<l.length) U
        omega
      · have J := getElem_inj hd (by omega : l.length-1<l.length)
          (by omega : j+1<l.length) V
        omega
  subst j
  have close : R last first := by rwa [← F] at Z
  have l3 : 3≤l.length := by omega
  have closed (x y : Nat) (hx : x∈l) (hy : R x y) : y∈l := by
    obtain ⟨i,hi,E⟩ := List.mem_iff_getElem.1 hx
    subst x
    by_cases A : i=0
    · subst i
      have S := symm last first close
      have T := hch 0 (by omega)
      have Hne : last≠l[1] := by
        intro G
        have J := getElem_inj hd (by omega : l.length-1<l.length)
          (by omega : 1<l.length) G
        omega
      rcases neigh 0 pos y last l[1] Hne S T hy with rfl|rfl
      · exact List.getElem_mem _
      · exact List.getElem_mem _
    · by_cases B : i=l.length-1
      · subst i
        have Hne : first≠prev := by
          intro G
          have J := getElem_inj hd pos (by omega : l.length-2<l.length) G
          omega
        rcases neigh (l.length-1) (by omega) y first prev Hne close prevEdge hy with rfl|rfl
        · exact List.getElem_mem _
        · exact List.getElem_mem _
      · rcases ni i (by omega) (by omega) y hy with rfl|rfl
        · exact List.getElem_mem _
        · exact List.getElem_mem _
  have closedPaths {x y : Nat} (h : ConnectedBy R x y) : x∈l → y∈l := by
    induction h with
    | refl => exact id
    | edge H => exact fun M => closed _ _ M H
    | trans _ _ IH JH => exact fun H => JH (IH H)
  have cover (v : Nat) : v∈l ↔ v<n :=
    ⟨fun hv => (List.mem_range.1 (hr hv)),
      fun hv => closedPaths (conn first v (valid 0 pos) hv) (List.getElem_mem pos)⟩
  have L : Chain (Adj a) l := fun i hi => hAdj _ _ (hch i hi)
  have Edge : Adj a last first := hAdj _ _ close
  have H : ∃ t, l=first::t := List.head?_eq_some_iff.1 firstH
  obtain ⟨t,ht⟩ := H
  have N : l.getLast?=some last := lastH
  rw [ht] at hd cover L N
  exact ⟨first,t,hn,hd,cover,chain_route a first last t L N Edge⟩

#print axioms connected_degree_two_cycle


theorem classification_if_signedSeeds
    (signed : ∀ a r : Nat, 2≤a → 0<r → r<2*a+1 → r≠a →
      Hamiltonian a (a*(2*a+1)+r)) (a n : Nat) (ha : 1≤a) :
    Hamiltonian a n ↔ Predicted a n :=
  classification_of_core ⟨below_critical,central_hole,signed,later_central⟩ a n ha

#print axioms classification_if_signedSeeds

end Toeplitz
