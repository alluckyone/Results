import SeamAtlas

namespace Exchange.Seam
variable {X Y Z E F K : Type} {G : Graph E}

/-- The list contains the new state after each step, not the known start. -/
inductive Script (G : Graph E) : Mask E → List (Mask E) → Mask E → Prop where
  | nil {x} : G.Tour [] x → Script G x [] x
  | cons {x y z w} : G.Tour [] x → G.move x y → Script G y w z → Script G x (y :: w) z

theorem Script.start {x w z} (h : Script G x w z) : G.Tour [] x := by cases h <;> assumption

theorem scripts {x z n} :
    Walk (G.Tour []) G.move x z n ↔ ∃ w, Script G x w z ∧ w.length = n := by
  constructor
  · intro h
    induction h with
    | nil t => exact ⟨[],.nil t,rfl⟩
    | cons t m _ ih =>
      obtain ⟨w,p,rfl⟩ := ih
      exact ⟨_,.cons t m p,rfl⟩
  · rintro ⟨w,p,rfl⟩
    induction p with
    | nil t => exact .nil t
    | cons t m _ ih => exact .cons t m ih

theorem Graph.changed {x y} (m : G.move x y) : x ≠ y := fun e => m.1 ((diff_empty _ _).mpr e)

/-- Suppress precisely the steps invisible to the observation. -/
noncomputable def seen (f : X → Y) (x : X) : List X → List Y
  | [] => []
  | y :: w => by
    classical
    exact if f x = f y then seen f y w else f y :: seen f y w

theorem seen_stay (f : X → Y) {x y} (eq : f x = f y) (w) :
    seen f x (y :: w) = seen f y w := by rw [seen,if_pos eq]

theorem seen_change (f : X → Y) {x y} (ne : f x ≠ f y) (w) :
    seen f x (y :: w) = f y :: seen f y w := by rw [seen,if_neg ne]

theorem seen_comp (f : X → Y) (g : Y → Z) (x w) :
    seen g (f x) (seen f x w) = seen (g ∘ f) x w := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih =>
    by_cases e : f x = f y
    · rw [seen_stay _ e,seen_stay (g ∘ f) (congrArg g e),e,ih]
    · rw [seen_change _ e,seen,seen,ih]
      rfl

theorem seen_length (f : X → Y) (x w) : (seen f x w).length ≤ w.length := by
  induction w generalizing x with
  | nil => exact Nat.le_refl _
  | cons y w ih =>
    have h := ih y
    rw [seen]
    split <;> simp only [List.length_cons] <;> omega

def viewAt (f : E → F) (x : Mask F) : Mask E := x ∘ f

namespace Join
variable {A : Shore E} {B : Shore F} (J : Join A B K)
    (a : A.close.Regular) (b : B.close.Regular) {s t : Mask K}

theorem agree (x : Mask K) :
    viewAt B.port (viewAt J.r x) = viewAt A.port (viewAt J.l x) := (J.restrictions x).symm

theorem common (x w) :
    seen (viewAt A.port) (viewAt J.l x) (seen (viewAt J.l) x w) =
    seen (viewAt B.port) (viewAt J.r x) (seen (viewAt J.r) x w) := by
  rw [seen_comp,seen_comp,show viewAt B.port ∘ viewAt J.r = viewAt A.port ∘ viewAt J.l
    from funext J.agree]

theorem timed_inj {w z : List (Mask K)} (l : w.map (viewAt J.l) = z.map (viewAt J.l))
    (r : w.map (viewAt J.r) = z.map (viewAt J.r)) : w = z := by
  induction w generalizing z with
  | nil => cases z <;> simp at l ⊢
  | cons x w ih =>
    cases z with
    | nil => contradiction
    | cons y z =>
      obtain ⟨p,u⟩ := List.cons.inj l
      obtain ⟨q,v⟩ := List.cons.inj r
      rw [J.ext p q,ih u v]

theorem timed_pair (u : List (Mask E)) (v : List (Mask F)) :
    (∃ w : List (Mask K), w.map (viewAt J.l) = u ∧ w.map (viewAt J.r) = v) ↔
    u.map (viewAt A.port) = v.map (viewAt B.port) := by
  constructor
  · rintro ⟨w,rfl,rfl⟩
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => (J.agree x).symm
  · intro e
    induction u generalizing v with
    | nil =>
      cases v with
      | nil => exact ⟨[],rfl,rfl⟩
      | cons => contradiction
    | cons x u ih =>
      cases v with
      | nil => contradiction
      | cons y v =>
        obtain ⟨p,q⟩ := List.cons.inj e
        obtain ⟨z,l,r⟩ := J.paste x y p
        obtain ⟨w,f,g⟩ := ih v q
        exact ⟨z :: w,by rw [List.map_cons,f]; exact congrArg (· :: u) l,
          by rw [List.map_cons,g]; exact congrArg (· :: v) r⟩

include a b

theorem separate {w} (p : Script J.graph s w t) :
    Script A.close (viewAt J.l s) (seen (viewAt J.l) s w) (viewAt J.l t) ∧
    Script B.close (viewAt J.r s) (seen (viewAt J.r) s w) (viewAt J.r t) ∧
    (seen (viewAt J.l) s w).length + (seen (viewAt J.r) s w).length =
      w.length + (seen (viewAt J.seam) s w).length := by
  induction p with
  | nil h =>
    obtain ⟨l,r⟩ := (J.tour a b [] [] _).mp h
    exact ⟨.nil l,.nil r,rfl⟩
  | @cons x y z w h m tail ih =>
    obtain ⟨l,r⟩ := (J.tour a b [] [] _).mp h
    obtain ⟨u,v,n⟩ := ih
    rcases (J.move a b h.2.1 tail.start.2.1).mp m with ⟨f,e⟩|⟨e,f⟩|⟨f,g,d⟩
    · have k : viewAt J.seam x = viewAt J.seam y :=
        (J.agree x).symm.trans ((congrArg (viewAt B.port) e).trans (J.agree y))
      rw [seen_change (viewAt J.l) (Graph.changed f),seen_stay (viewAt J.r) e,
        seen_stay _ k,show viewAt J.r x = viewAt J.r y from e]
      exact ⟨.cons l f u,v,by simp only [List.length_cons]; omega⟩
    · have k : viewAt J.seam x = viewAt J.seam y := congrArg (viewAt A.port) e
      rw [seen_stay (viewAt J.l) e,seen_change (viewAt J.r) (Graph.changed f),
        seen_stay _ k,show viewAt J.l x = viewAt J.l y from e]
      exact ⟨u,.cons r f v,by simp only [List.length_cons]; omega⟩
    · rw [seen_change (viewAt J.l) (Graph.changed f),seen_change (viewAt J.r) (Graph.changed g),
        seen_change (viewAt J.seam) d]
      exact ⟨.cons l f u,.cons r g v,by simp only [List.length_cons]; omega⟩

def Realizes (x y : Mask K) (l : List (Mask E)) (r : List (Mask F)) :=
  ∃ w, Script J.graph x w y ∧ seen (viewAt J.l) x w = l ∧ seen (viewAt J.r) x w = r

#print axioms scripts
#print axioms seen_comp
#print axioms common
#print axioms timed_inj
#print axioms timed_pair
#print axioms separate
end Join
end Exchange.Seam
