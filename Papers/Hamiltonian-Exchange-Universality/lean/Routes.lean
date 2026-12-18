import Wiring

namespace Exchange.Network
open Options

variable {α ι : Type} {n : Nat}

private theorem around {P : Fin (n+1) → Prop} (step : ∀ i, P i → P (forward i))
    {i : Fin (n+1)} (h : P i) (j : Fin (n+1)) : P j := by
  have last : ∀ k, P k → P (Fin.last n) := by
    intro k
    induction k using Fin.reverseInduction with
    | last => exact id
    | cast k ih => exact fun u => ih (by simpa using step _ u)
  induction j using Fin.induction with
  | zero => simpa using step _ (last _ h)
  | succ j ih => simpa using step _ ih

private theorem constant (f : Fin (n+1) → α) (e : ∀ i, f i = f (forward i)) (i : Fin (n+1)) :
    f i = f 0 :=
  around (P := fun j => f j = f 0) (fun j u => (e j).symm.trans u) (i := 0) rfl i

/- Work directly with all eight labels at each occurrence. In a row
with a crossing, equality of the B and side labels propagates forwards;
equality of the B and A labels then propagates backwards. -/
private theorem row (U V : Fin (n+1) → Bool → Bool → α) (fire : Fin (n+1) → Bool) (dead : Bool)
    (failed : dead = true ↔ ∀ i, fire i = false)
    (opt : ∀ i b s, U i b s = V i b (s ^^ fire i))
    (main : ∀ i : Fin n, V i.castSucc false false = U i.succ false false)
    (back : ∀ i, V (forward i) true false = U i true false)
    (side : ∀ i, V i false true = U i true true)
    (wrap : ∀ i, V i true true = U (forward i) false true) :
    ∀ i b s, U i b s = V i b s ∧
      U i b s = if dead && (b || s) then
        (if s then U 0 false true else V 0 true false) else U 0 false false := by
  let a i := U i false false
  let d i := V i false false
  let b i := V i true false
  let z i := U i false true
  have straight (i) (h : fire i = false) :
      d i = a i ∧ b (forward i) = b i ∧ z (forward i) = z i ∧ U i true true = z i := by
    have e := opt i
    simp only [h,Bool.xor_false] at e
    have r := (side i).symm.trans (e false true).symm
    exact ⟨(e false false).symm,(back i).trans (e true false),
      (wrap i).symm.trans ((e true true).symm.trans r),r⟩
  have cross (i) (h : fire i = true) :
      a i = b i ∧ d i = z i ∧ b (forward i) = z (forward i) ∧ U i true true = a i := by
    have e := opt i
    simp only [h,Bool.xor_true,Bool.not_true,Bool.not_false] at e
    have r := (e false false).trans (side i)
    exact ⟨r.trans (e true true),(e false true).symm,
      (back i).trans ((e true false).trans (wrap i)),r.symm⟩
  have uniform (eq : ∀ i, d i = a i) (i) : a i = a 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (main i).symm.trans ((eq _).trans ih)
  cases dead with
  | true =>
    have off := failed.mp rfl
    have t := fun i => straight i (off i)
    have ha := uniform (fun i => (t i).1)
    have hb := constant b (fun i => (t i).2.1.symm)
    have hz := constant z (fun i => (t i).2.2.1.symm)
    intro i p s
    refine ⟨by simpa [off] using opt i p s,?_⟩
    cases p <;> cases s
    · exact ha i
    · exact hz i
    · exact (back i).symm.trans (hb _)
    · exact (t i).2.2.2.trans (hz i)
  | false =>
    have hit : ∃ i, fire i = true := by
      apply Classical.byContradiction
      exact fun h => Bool.noConfusion (failed.mpr fun i => by
        cases e : fire i with
        | false => rfl
        | true => exact False.elim (h ⟨i,e⟩))
    obtain ⟨k,hk⟩ := hit
    have bz : ∀ i, b i = z i := by
      apply around (P := fun i => b i = z i) _ (i := forward k) (cross k hk).2.2.1
      intro i h
      cases e : fire i with
      | true => exact (cross i e).2.2.1
      | false => exact (straight i e).2.1.trans (h.trans (straight i e).2.2.1.symm)
    have da (i) : d i = a i := by
      cases e : fire i with
      | false => exact (straight i e).1
      | true => exact (cross i e).2.1.trans ((bz i).symm.trans (cross i e).1.symm)
    have ha := uniform da
    have hb (i) : b i = a 0 := by
      apply Classical.byContradiction
      intro ne
      have bad (j) (g : b j ≠ a 0) : b (forward j) ≠ a 0 := by
        cases e : fire j with
        | false => rwa [(straight j e).2.1]
        | true => exact False.elim (g ((cross j e).1.symm.trans (ha j)))
      exact around bad ne k ((cross k hk).1.symm.trans (ha k))
    have hz (i) := (bz i).symm.trans (hb i)
    have allU (i p s) : U i p s = a 0 := by
      cases p <;> cases s
      · exact ha i
      · exact hz i
      · exact (back i).symm.trans (hb _)
      · cases e : fire i
        · exact (straight i e).2.2.2.trans (hz i)
        · exact (cross i e).2.2.2.trans (ha i)
    intro i p s
    have allV := (opt i p (s ^^ fire i)).symm.trans (allU _ _ _)
    simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at allV
    exact ⟨(allU i p s).trans allV.symm,allU i p s⟩

variable (G : Network ι)

abbrev Key := Option (G.Row × Bool)

def boxKey (r : Readout ι) (o : G.Pos) (b s : Bool) : G.Key :=
  if CNF.closed r (G.clause o.1) && (b || s) then some (o.1,s) else none

def keyAt (r : Readout ι) (q : Box G.size) (s : Bool) :=
  G.boxKey r (G.loc q).1 (G.loc q).2 s

/-- Only the closed false clauses require separate colours. A fusion
joint inherits the colour at the input of the subdivided option. -/
def key (r : Readout ι) : G.Socket → G.Key
  | ⟨i,.box j s⟩ => G.keyAt r ⟨i,j⟩ s
  | ⟨i,.joint j⟩ => G.keyAt r ⟨i,cut ((r i).getD false) j⟩ true

theorem key_point (r : Readout ι) (o : G.Pos) (b s : Bool) :
    G.key r (G.point o b s) = G.boxKey r o b s := by
  change G.keyAt r (G.box (o,b)) s = _
  rw [keyAt,G.locate]

theorem key_wire (r : Readout ι) (w : G.Socket) : G.key r (G.wire w) = G.key r w := by
  rcases w with ⟨i,⟨j,s⟩|j⟩
  · rw [wire,route,key_point,key,keyAt]
    generalize G.loc ⟨i,j⟩ = p
    rcases p with ⟨o,(_|_)⟩ <;> cases s <;> simp [send,boxKey,roll,undo]
  · rfl

private theorem forced_box (r : Readout ι) (q : Box G.size)
    (h : CNF.closed r (G.clause (G.loc q).1.1) = true) :
    r q.1 = some (!(G.sign q.1 q.2)) := by
  have f := List.all_eq_true.mp h _ (List.mem_map_of_mem (listed (G.loc q).1.2))
  have e : signed G.sign q = G.lit (G.loc q).1 := by
    have t := G.literal (G.loc q).1 (G.loc q).2
    rwa [Prod.eta,G.place] at t
  change (r (G.lit (G.loc q).1).1 == some (!(G.lit (G.loc q).1).2)) = true at f
  rw [← e] at f
  exact beq_iff_eq.mp f

theorem key_option (r : Readout ι) (i : ι) (c : Bool)
    (ok : ∀ b, r i = some b → b = c) (u : Pin (G.size i)) :
    G.key r ⟨i,u⟩ = G.key r ⟨i,mate (G.sign i) c u⟩ := by
  let f : Options.Port (G.size i) → G.Key := Sum.elim (fun p => G.key r ⟨i,p⟩)
    (fun p => G.key r ⟨i,p⟩)
  apply ((contract (G.sign i) c f).mpr ?_).1 u
  constructor
  · intro j s
    change G.keyAt r ⟨i,j⟩ s = G.keyAt r ⟨i,j⟩ (s ^^ (G.sign i j == c))
    cases h : CNF.closed r (G.clause (G.loc ⟨i,j⟩).1.1)
    · simp [keyAt,boxKey,h]
    · have e := ok _ (G.forced_box r ⟨i,j⟩ h)
      simp [← e]
  · intro j
    suffices G.keyAt r ⟨i,cut ((r i).getD false) j⟩ true = G.keyAt r ⟨i,cut c j⟩ true from
      ⟨this,this⟩
    cases e : r i with
    | some b => simp [ok b e]
    | none =>
      have none (t : Fin (G.size i+1)) : CNF.closed r (G.clause (G.loc ⟨i,t⟩).1.1) = false := by
        apply Bool.not_eq_true _ |>.mp
        intro h
        have := G.forced_box r ⟨i,t⟩ h
        simp [e] at this
      simp [keyAt,boxKey,none]

def full (x : Bits ι) : Readout ι := fun i => some (x i)

theorem full_closed (x : Bits ι) (c : Clause ι) :
    CNF.closed (full x) c = CNF.fails x c := by
  have eq : (fun l : ι × Bool => full x l.1 == some (!l.2)) = fun l => x l.1 != l.2 := by
    funext ⟨i,b⟩; cases b <;> cases h : x i <;> simp [full,h]
  rw [CNF.closed,eq]; rfl

private theorem trigger (x : Bits ι) (j : G.Row) :
    CNF.closed (full x) (G.clause j) = true ↔
      ∀ i, ((G.lit ⟨j,i⟩).2 == x (G.lit ⟨j,i⟩).1) = false := by
  rw [full_closed,CNF.fails,List.all_eq_true,clause,List.forall_mem_map]
  simp [listed]
  constructor <;> exact fun h i => Ne.symm (h i)

/-- Every edge-constant labelling of the fused option and wire graph
factors through `key`. No equality of component counts is assumed. -/
theorem classify (x : Bits ι) (f : G.Port → α)
    (opt : ∀ i u, f (G.input ⟨i,u⟩) = f (G.output ⟨i,mate (G.sign i) (x i) u⟩))
    (line : ∀ w, f (G.output w) = f (G.input (G.wire w))) :
    ∃ paint : G.Key → α, ∀ w,
      f (G.input w) = paint (G.key (full x) w) ∧ f (G.output w) = paint (G.key (full x) w) := by
  have old (i) := (contract (G.sign i) (x i) (fun v => f ⟨i,v⟩)).mp
    ⟨opt i,fun j => line ⟨i,.joint j⟩⟩
  let U (o : G.Pos) (b s) := f (G.input (G.point o b s))
  let V (o : G.Pos) (b s) := f (G.output (G.point o b s))
  have box (o : G.Pos) (b s) : U o b s = V o b (s ^^ ((G.lit o).2 == x (G.lit o).1)) := by
    rw [← G.literal o b]
    exact (old _).1 (G.box (o,b)).2 s
  have link (o : G.Pos) (b s) :
      V o b s = let a := G.send ((o,b),s); U a.1.1 a.1.2 a.2 := by
    have h := line (G.point o b s)
    rwa [wire,at_point] at h
  have localRow (j : G.Row) := row (fun i => U ⟨j,i⟩) (fun i => V ⟨j,i⟩)
    _ _ (G.trigger x j) (fun i => box ⟨j,i⟩)
    (fun i => by simpa [send,splice,roll] using link ⟨j,i.castSucc⟩ false false)
    (fun i => by simpa [send,undo] using link ⟨j,forward i⟩ true false)
    (fun i => link ⟨j,i⟩ false true) (fun i => link ⟨j,i⟩ true true)
  let main (j : G.Row) := U ⟨j,0⟩ false false
  have join (j : G.Row) : main j = main (forward j) := by
    obtain ⟨a,b⟩ := localRow j (Fin.last _) false false
    have e : U ⟨j,Fin.last _⟩ false false = main j := by simpa [main] using b
    exact e.symm.trans (a.trans (by
      simpa [main,send,splice,roll] using link ⟨j,Fin.last _⟩ false false))
  let paint : G.Key → α
    | none => main 0
    | some (j,s) => if s then U ⟨j,0⟩ false true else V ⟨j,0⟩ true false
  have raw (o : G.Pos) (b s) : U o b s = paint (G.boxKey (full x) o b s) ∧
      V o b s = paint (G.boxKey (full x) o b s) := by
    obtain ⟨a,h⟩ := localRow o.1 o.2 b s
    change U o b s = V o b s at a
    rw [← a,and_self]
    unfold boxKey
    split
    · rename_i e; rw [if_pos e] at h; exact h
    · rename_i e; rw [if_neg e] at h; exact h.trans (constant main join _)
  have allBox (i) (j : Fin (G.size i+1)) (s) :
      f (G.input ⟨i,.box j s⟩) = paint (G.key (full x) ⟨i,.box j s⟩) ∧
      f (G.output ⟨i,.box j s⟩) = paint (G.key (full x) ⟨i,.box j s⟩) := by
    have eq := raw (G.loc ⟨i,j⟩).1 (G.loc ⟨i,j⟩).2 s
    simp only [U,V,point,Prod.eta] at eq
    rw [G.place] at eq
    exact eq
  refine ⟨paint,?_⟩
  rintro ⟨i,⟨j,s⟩|j⟩
  · exact allBox i j s
  · obtain ⟨a,b⟩ := (old i).2 j
    have h := (allBox i (cut (x i) j) true).1
    exact ⟨b.trans h,a.trans h⟩

#print axioms key_wire
#print axioms key_option
#print axioms classify

end Exchange.Network
