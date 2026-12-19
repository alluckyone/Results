import Std

namespace Exchange.Circuits

/- Follow A forwards and B *backwards*. At a straight box the two side
   labels have to agree. At a crossing the two main labels must agree
   instead; the two side labels become the next pair of main labels. -/
def trace {α : Type} : List Bool → α → α → α → List α → α → α → α → Prop
  | [], a,b,s, ts, u,v,w => ts = [] ∧ u = a ∧ v = b ∧ w = s
  | _::_, _,_,_, [], _,_,_ => False
  | false::xs, a,b,s, t::ts, u,v,w => s = t ∧ trace xs a b t ts u v w
  | true::xs, a,b,s, t::ts, u,v,w => a = b ∧ trace xs s t t ts u v w

variable {α : Type} {xs : List Bool} {a b s u v w : α} {ts : List α}

private theorem open_pass (h : trace xs a b s ts u v w) :
    (true ∈ xs → a = b ∧ u = s ∧ v = w) ∧
    (true ∉ xs → u = a ∧ v = b ∧ w = s) ∧
    (w = s → ts = List.replicate xs.length s) := by
  induction xs generalizing a b s ts with
  | nil => simp [trace] at h; simp [h]
  | cons f xs ih =>
    cases ts with
    | nil => simp [trace] at h
    | cons t ts =>
      cases f with
      | false =>
        obtain ⟨rfl,h'⟩ := show s = t ∧ trace xs a b t ts u v w from h
        simpa [List.replicate_succ] using ih h'
      | true =>
        obtain ⟨e,h'⟩ := show a = b ∧ trace xs s t t ts u v w from h
        obtain ⟨yes,no,last⟩ := ih h'
        have facts : u = s ∧ v = w ∧ (w = s → t = s) := by
          by_cases hit : true ∈ xs
          · obtain ⟨rfl,rfl,rfl⟩ := yes hit
            exact ⟨rfl,rfl,fun _ => rfl⟩
          · obtain ⟨rfl,rfl,rfl⟩ := no hit
            exact ⟨rfl,rfl,id⟩
        refine ⟨fun _ => ⟨e,facts.1,facts.2.1⟩, by simp, fun hw => ?_⟩
        obtain rfl := facts.2.2 hw
        simp [last hw, List.replicate_succ]

/-- Close the side and B wraps, leaving the A backbone open. For *any*
label set the only freedom is the main label and, iff false, B and side. -/
theorem clause (xs : List Bool) (a b s : α) (ts : List α) (u : α) :
    trace xs a b s ts u b s ↔
      u = a ∧ ts = List.replicate xs.length s ∧ (true ∈ xs → a = b ∧ b = s) := by
  constructor
  · intro h
    obtain ⟨yes,no,last⟩ := open_pass h
    refine ⟨?_,last rfl,fun ht => ⟨(yes ht).1,(yes ht).2.2⟩⟩
    by_cases ht : true ∈ xs
    · obtain ⟨rfl,rfl,rfl⟩ := yes ht; rfl
    · exact (no ht).1
  · rintro ⟨hu,ht,h⟩
    subst u ts
    induction xs generalizing a b s with
    | nil => simp [trace]
    | cons f xs ih =>
      cases f with
      | false =>
        simp only [List.length_cons,List.replicate_succ,trace]
        exact ⟨trivial,ih _ _ _ (fun ht => h (List.mem_cons_of_mem _ ht))⟩
      | true =>
        obtain ⟨rfl,rfl⟩ := h (by simp)
        simp only [List.length_cons,List.replicate_succ,trace]
        exact ⟨trivial,ih _ _ _ (by simp)⟩

def choices (xs : List Bool) (main : Bool) : List (Bool × Bool) :=
  [(false,false),(false,true),(true,false),(true,true)].filter fun (b,s) =>
    !xs.contains true || (main == b && b == s)

theorem choices_iff (xs : List Bool) (main b s : Bool) :
    (b,s) ∈ choices xs main ↔ ∃ ts u, trace xs main b s ts u b s := by
  simp only [choices,List.mem_filter,clause]
  cases main <;> cases b <;> cases s <;> simp

/- Record B and the initial side label per clause. `clause` proves
that these and the incoming A label determine all omitted labels. -/
abbrev Record := List (Bool × Bool)

def spliced : List (List Bool) → Bool → Record → Bool → Prop
  | [], a, [], z => z = a
  | c::cs, a, (b,s)::rs, z => ∃ ts u, trace c a b s ts u b s ∧ spliced cs u rs z
  | _, _, _, _ => False

private def prepend (pairs : Record) (tails : List Record) :=
  pairs.flatMap fun q => tails.map (q :: ·)

private theorem mem_prepend {q : Bool × Bool} {qs rs : Record} {tails : List Record} :
    q :: rs ∈ prepend qs tails ↔ q ∈ qs ∧ rs ∈ tails := by simp [prepend]

private theorem prepend_length (qs : Record) (tails : List Record) :
    (prepend qs tails).length = qs.length * tails.length := by
  induction qs with
  | nil => simp [prepend]
  | cons q qs ih => simp [prepend,Nat.succ_mul,Nat.add_comm] at ih ⊢; omega

private theorem prepend_nodup {qs : Record} {tails : List Record}
    (h : qs.Nodup) (t : tails.Nodup) : (prepend qs tails).Nodup := by
  induction qs with
  | nil => simp [prepend]
  | cons q qs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp h
    rw [prepend,List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_,ih rest,?_⟩
    · exact List.Pairwise.imp (fun ne e => ne (List.cons.inj e).2) t
    · intro x hx y hy e
      obtain ⟨rs,_,rfl⟩ := List.mem_map.mp hx
      subst y
      exact fresh (mem_prepend.mp hy).1

def records (main : Bool) : List (List Bool) → List Record
  | [] => [[]]
  | c::cs => prepend (choices c main) (records main cs)

/-- Enumeration is exact even before closing the final A wrap. -/
theorem splice (cs : List (List Bool)) (a z : Bool) (rs : Record) :
    spliced cs a rs z ↔ z = a ∧ rs ∈ records a cs := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp [spliced,records]
  | cons c cs ih =>
    cases rs with
    | nil => simp [spliced,records,prepend]
    | cons q rs =>
      obtain ⟨b,s⟩ := q
      rw [spliced,records,mem_prepend,choices_iff]
      constructor
      · rintro ⟨ts,u,h,p⟩
        have e := ((clause _ _ _ _ _ _).mp h).1
        subst u
        obtain ⟨last,tail⟩ := (ih rs).mp p
        exact ⟨last,⟨ts,a,h⟩,tail⟩
      · rintro ⟨e,⟨ts,u,h⟩,p⟩
        have := ((clause _ _ _ _ _ _).mp h).1
        subst u
        exact ⟨ts,a,h,(ih rs).mpr ⟨e,p⟩⟩

theorem unique_records (a : Bool) (cs : List (List Bool)) : (records a cs).Nodup := by
  induction cs with
  | nil => simp [records]
  | cons c cs ih =>
    exact prepend_nodup (qs := choices c a) (List.filter_sublist.nodup (by decide)) ih

def colourings (main : Bool) (cs : List (List Bool)) := (records main cs).length

theorem count (cs : List (List Bool)) :
    colourings false cs + colourings true cs =
      2 ^ (1 + 2 * (cs.filter fun c => !c.contains true).length) := by
  have aux (b : Bool) : colourings b cs = 2 ^ (2 * (cs.filter fun c => !c.contains true).length) := by
    unfold colourings
    induction cs with
    | nil => simp [records]
    | cons x xs ih =>
      have size : (choices x b).length = if x.contains true then 1 else 4 := by
        cases h : x.contains true <;> cases b <;> simp only [choices,h] <;> decide
      rw [records,prepend_length,ih,size,List.filter_cons]
      cases h : x.contains true <;> simp [Nat.mul_add,Nat.pow_add,Nat.mul_comm]
  rw [aux,aux,Nat.pow_add]; simp [Nat.two_mul]

/-- A single extra box with its side output fed back to the side input. -/
theorem marker (x : Bool) (a s u : α) :
    (if x then u = s ∧ s = a else u = a ∧ s = s) ↔ u = a ∧ (x = true → s = a) := by
  cases x <;> simp
  rintro rfl; rfl

/- The two cuts in a fusion leave odd paths. The outside bits say
whether the new incident edge at either end of the path was taken. -/
def fit (a : Bool) : List Bool → Bool → Prop
  | [], b => a ≠ b
  | x::xs, b => a ≠ x ∧ fit x xs b

def alternating (a : Bool) : Nat → List Bool
  | 0 => [!a]
  | n+1 => (!a) :: a :: alternating a n

theorem cut {n : Nat} (a b : Bool) (es : List Bool) (h : es.length = 2*n+1) :
    fit a es b ↔ a = b ∧ es = alternating a n := by
  induction n generalizing es with
  | zero =>
    match es with
    | [] => simp at h
    | [x] => cases a <;> cases b <;> cases x <;> simp [fit,alternating]
    | x::y::ys => simp at h
  | succ n ih =>
    match es with
    | [] | [_] => simp at h <;> omega
    | x::y::ys =>
      simp only [List.length_cons] at h
      have tail := ih ys (by omega)
      simp only [fit,alternating,List.cons.injEq]
      cases a <;> cases x <;> cases y <;> simp [tail,and_comm]

/-- Match at v and u (the last two inequalities). Exactly the two
consistent choices survive, including all interior edge selections. -/
theorem fusion {m n : Nat} (a b c d : Bool) (xs ys : List Bool)
    (hx : xs.length = 2*m+1) (hy : ys.length = 2*n+1) :
    (fit a xs b ∧ fit c ys d ∧ a ≠ c ∧ b ≠ d) ↔
    b = a ∧ c = !a ∧ d = !a ∧ xs = alternating a m ∧ ys = alternating (!a) n := by
  rw [cut a b xs hx, cut c d ys hy]
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- In the selected colour the cut edge is subdivided, with exactly
one extension of any consistent endpoint labelling. -/
theorem subdivision (a b u v : α) :
    (a = v ∧ v = u ∧ u = b) ↔ a = b ∧ u = a ∧ v = a := by
  constructor <;> rintro ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

#print axioms clause
#print axioms choices_iff
#print axioms splice
#print axioms unique_records
#print axioms count
#print axioms marker
#print axioms fusion
#print axioms subdivision

end Exchange.Circuits
