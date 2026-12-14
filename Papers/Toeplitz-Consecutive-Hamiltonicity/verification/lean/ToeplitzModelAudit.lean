import ToeplitzTheorem
namespace Toeplitz

def UniversityPuzzle (n : Nat) : Prop :=
  ∃ start tail, (start::tail).Nodup ∧
    (∀ v, v ∈ start::tail ↔ 1 ≤ v ∧ v ≤ n) ∧
    Route 2 start start tail

theorem adj_translate_iff (a n x y : Nat) :
    Adj a (n+x) (n+y) ↔ Adj a x y := by unfold Adj; omega

theorem route_translate_iff (a n x y : Nat) (tail : List Nat) :
    Route a (n+x) (n+y) (tail.map (n+·)) ↔ Route a x y tail := by
  induction tail generalizing y with
  | nil => exact adj_translate_iff a n y x
  | cons z t ih => simp only [List.map_cons, Route, adj_translate_iff, ih]

theorem universityPuzzle_iff (n : Nat) : UniversityPuzzle n ↔ Hamiltonian 2 n := by
  constructor
  · rintro ⟨s, t, D, M, R⟩
    have hs := (M s).1 (List.mem_cons_self ..)
    have Hmap : (s::t).map (fun v => 1+(v-1)) = s::t := by
      calc
        _ = List.map id (s::t) := List.map_congr_left (fun v hv => by
          have := (M v).1 hv
          simp only [id_eq]
          omega)
        _ = _ := List.map_id _
    have htail : t.map (fun v => 1+(v-1)) = t := by
      simpa only [List.map_cons, List.cons.injEq] using congrArg List.tail Hmap
    have hstart : 1+(s-1)=s := by omega
    have H3 : 3 ≤ n := by
      cases t with
      | nil => unfold Route Adj at R; omega
      | cons z l =>
        have hz := (M z).1 (List.mem_cons_of_mem s (List.mem_cons_self ..))
        have A : Adj 2 s z := R.1
        unfold Adj at A
        omega
    refine ⟨s-1,t.map (·-1),H3,?_,?_,?_⟩
    · have hm : ((s-1)::(t.map (·-1))).map (1+·) = s::t := by
        simpa [List.map_map, Function.comp_def] using Hmap
      have W : (((s-1)::(t.map (·-1))).map (1+·)).Nodup := hm ▸ D
      exact List.Pairwise.of_map (1+·) (fun _ _ (H : _ ≠ _) e => H (congrArg (1+·) e)) W
    · intro v
      have hm : ((s-1)::(t.map (·-1))).map (1+·) = s::t := by
        simpa [List.map_map, Function.comp_def] using Hmap
      have K : (1+v) ∈ s::t ↔ v ∈ (s-1)::t.map (·-1) := by
        rw [← hm, List.mem_map]
        constructor
        · rintro ⟨u,hu,h⟩
          exact (show u=v by omega) ▸ hu
        · intro hv
          exact ⟨v,hv,rfl⟩
      rw [← K, M]
      omega
    · apply (route_translate_iff 2 1 (s-1) (s-1) _).1
      simpa [List.map_map, Function.comp_def, htail, hstart] using R
  · rintro ⟨s,t,_,D,M,R⟩
    have Hmap : ((s::t).map (1+·)).Nodup :=
      List.Pairwise.map (1+·) (fun _ _ h e => h (Nat.add_left_cancel e)) D
    refine ⟨1+s,t.map (1+·),Hmap,?_,(route_translate_iff 2 1 s s t).2 R⟩
    intro v
    change v ∈ (s::t).map (1+·) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have := (M u).1 hu
      omega
    · intro hv
      exact ⟨v-1,(M _).2 (by omega),by omega⟩

theorem universityPuzzle_classification (n : Nat) :
    UniversityPuzzle n ↔ n=5 ∨ n≥10 := by
  rw [universityPuzzle_iff]
  have H := classification 2 n (by decide)
  dsimp at H
  rw [H]
  omega

#print axioms universityPuzzle_classification

/-- Ordinary absolute difference, with no reduction modulo the order. -/
def AbsStep (a x y : Nat) : Prop :=
  let d := ((x : Int) - (y : Int)).natAbs
  d = a ∨ d = a+1

/-- Check every consecutive pair of an explicitly written list. -/
def AbsChain (a : Nat) : List Nat → Prop
  | x :: y :: zs => AbsStep a x y ∧ AbsChain a (y :: zs)
  | _ => True

theorem adj_absStep (a x y : Nat) : Adj a x y ↔ AbsStep a x y := by
  simp only [Adj, AbsStep, Int.natAbs_eq_iff]
  omega

theorem route_absChain (a t x : Nat) (ys : List Nat) :
    Route a t x ys ↔ AbsChain a (x :: (ys ++ [t])) := by
  induction ys generalizing x with
  | nil =>
    simp only [Route, List.nil_append, AbsChain, and_true]
    exact adj_absStep a x t
  | cons y ys ih =>
    simp only [Route, List.cons_append, AbsChain, adj_absStep, ih]

/-- Direct prose model on an interval, with the first label appended to close it. -/
def ExactCircle (a lo n : Nat) : Prop :=
  ∃ first rest, (first :: rest).Nodup ∧
    (∀ v, v ∈ first :: rest ↔ lo ≤ v ∧ v < lo+n) ∧
    AbsChain a (first :: (rest ++ [first]))

theorem manuscript_model_iff (a n : Nat) :
    Hamiltonian a n ↔ (3 ≤ n ∧ ExactCircle a 0 n) := by
  unfold Hamiltonian ExactCircle
  constructor
  · rintro ⟨x,ys,h3,d,m,r⟩
    exact ⟨h3,x,ys,d,by simpa using m,(route_absChain a x x ys).1 r⟩
  · rintro ⟨h3,x,ys,d,m,r⟩
    exact ⟨x,ys,h3,d,by simpa using m,(route_absChain a x x ys).2 r⟩

theorem one_based_model_iff (n : Nat) : ExactCircle 2 1 n ↔ UniversityPuzzle n := by
  unfold ExactCircle UniversityPuzzle
  constructor
  · rintro ⟨x,ys,d,m,r⟩
    exact ⟨x,ys,d,fun v => (m v).trans (by omega),(route_absChain 2 x x ys).2 r⟩
  · rintro ⟨x,ys,d,m,r⟩
    exact ⟨x,ys,d,fun v => (m v).trans (by omega),(route_absChain 2 x x ys).1 r⟩

theorem original_circle_result (n : Nat) : ExactCircle 2 1 n ↔ n=5 ∨ n≥10 := by
  rw [one_based_model_iff, universityPuzzle_classification]

#print axioms manuscript_model_iff
#print axioms original_circle_result

end Toeplitz
