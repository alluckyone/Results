import BitWrite

namespace Exchange.FixedCeiling.BitMachine
open WordCNF

variable {q k m : Nat}
def ident (a : Var m q) := Codec.key.bits (key a)
def literal (a : Var m q × Bool) := pack (ident a.1) (truth a.2)
def coreLit (a : Core m q × Bool) := literal (.inl a.1,a.2)
def matrixBits (φ : CNF (Var m q)) := rows (rows literal) φ

theorem ident_inj : Faithful (ident (m := m) (q := q)) :=
  fun {_ _} h => key_inj _ _ (codec_inj Codec.key h)

namespace Time
variable {I : Type} {e : I → BitMachine.Word} {n : I → Nat}
  {j l : ∀ i, Fin (n i+1)} {s : ∀ i, Vector (Fin q) (n i+1)}
  {x : ∀ i, Var (n i) q}

theorem letter {a : I → Fin q} (index : Time e (fun i => num (j i).val))
    (value : Time e (fun i => num (a i).val)) :
    Time e (fun i => ident (.inl (.inl (j i,a i)))) :=
  (index.unary.cat value.unary).cons false

theorem flag (q : Nat) (index : Time e (fun i => num (j i).val)) :
    Time e (fun i => ident (q := q) (.inl (.inr (j i)))) :=
  (index.unary.cons false).cons true

private theorem row (H : Digraph q) (a : Time e (fun i => num (j i).val))
    (b : Time e (fun i => num (l i).val)) :
    Time e (fun i => rows (rows coreLit) (WordCNF.row H (j i) (l i))) := by
  have no := Time.const e (truth false)
  have yes := Time.const e (truth true)
  have nil := Time.const e []
  have flags := ((flag q b).pair no).pair (((flag q a).pair yes).pair nil)
  refine flags.pair (fixedGather (Exchange.indices q) (fun _ => rows coreLit)
    (fun i c => ((Exchange.indices q).filter fun d => !H c d).map fun d =>
      [(.inl (j i,c),false),(.inl (l i,d),false)]) ?_)
  intro c
  apply fixedMap
  intro d
  exact ((a.letter (a := fun _ => c) (.const _ _)).pair no).pair
    (((b.letter (a := fun _ => d) (.const _ _)).pair no).pair nil)

private theorem site (H : Digraph q) (w : Time e (fun i => letters (s i)))
    (a : Time e (fun i => num (j i).val)) :
    Time e (fun i => rows (rows coreLit) (WordCNF.site H (s i).get (j i))) := by
  have no := Time.const e (truth false)
  have yes := Time.const e (truth true)
  have nil := Time.const e []
  have nonempty := fixedMap (Exchange.indices q) (fun _ => coreLit)
    (fun i c => (.inl (j i,c),true))
    (fun c => (a.letter (a := fun _ => c) (.const _ _)).pair yes)
  have symbol := w.readLetter a
  have target := fixedFilterMap (Exchange.indices q) (fun _ => rows coreLit)
    (fun i c => [(.inr (j i),false),(.inl (j i,c),false)])
    (fun i c => c != (s i).get (j i))
    (fun c => ((Time.const _ (num c.val)).num_eq symbol).not.eq (fun i => by
      apply congrArg truth
      rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,Fin.ext_iff]
      simp))
    (fun c => ((flag q a).pair no).pair
      (((a.letter (a := fun _ => c) (.const _ _)).pair no).pair nil))
  have test := a.lt w.vectorLength.pred
  have adjacent : Time e (fun i => rows (rows coreLit)
      (if h : (j i).val < n i then WordCNF.row H (j i) ⟨(j i).val+1,by omega⟩ else [])) := by
    apply test.split
    · let D := {i // decide ((j i).val < n i+1-1) = true}
      have good (i : D) : (j i.val).val < n i.val := of_decide_eq_true i.property
      let next (i : D) : Fin (n i.val+1) := ⟨_,Nat.succ_lt_succ (good i)⟩
      exact (row H (l := next) (a.pull Subtype.val) (a.pull Subtype.val).succ).eq
        (fun i => by rw [dif_pos (good i)])
    · exact (Time.const _ []).eq (fun i => by
        have le : ¬(j i.val).val < n i.val := of_decide_eq_false i.property
        rw [dif_neg le]; rfl)
  apply ((nonempty.pair target).cat adjacent).eq
  intro i
  simp only [WordCNF.site,rows.append,rows]

private theorem gates (q : Nat) (a : Time e (fun i => num (n i))) :
    Time e (fun i => matrixBits (WordCNF.gates (n i) q)) := by
  have t := flag q (j := fun i => Fin.last (n i)) a
  let sw (b v : Bool) := pack (Codec.key.bits (.switch b)) (truth v)
  exact (Time.const e (pack (sw false false) (pack (sw true true) []))).pair
    (((Time.const e (sw false true)).pair ((Time.const e (sw true false)).pair
      ((t.pair (.const _ (truth true))).pair (.const _ [])))).pair (.const _ []))

theorem formula (H : Digraph q) (w : Time e (fun i => letters (s i))) :
    Time e (fun i => matrixBits (WordCNF.formula H (s i).get)) := by
  let c := fun i => symbol (n := n i+1)
  have body := gather c (fun _ => rows coreLit)
    (fun i => Exchange.indices (n i+1)) (fun i => WordCNF.site H (s i).get)
    w.vectorLength.indices (site H (j := fun r : (i : I) × Fin (n i+1) => r.2)
      (w.lift c) (arg e c))
  apply (body.cat (gates q w.vectorLength.pred)).eq
  intro i
  have keep (c : Clause (Core (n i) q)) : rows literal (Weighted.original c) = rows coreLit c := by
    rw [Weighted.original,rows.map]
    rfl
  simp only [WordCNF.formula,WordCNF.body,matrixBits,rows.append,rows.map,keep,Nat.succ_sub_one]

theorem repeated (k : Nat) (H : Digraph q) (w : Time e (fun i => letters (s i))) :
    Time e (fun i => matrixBits (WordCNF.repeated k H (s i).get)) := by
  let φ := fun i => WordCNF.formula H (s i).get
  let c := fun i => rows (literal (m := n i) (q := q))
  refine gather c c φ (fun _ => List.replicate ((k+1)/2)) (formula H w) ?_
  exact copies _ (c := fun r : (i : I) × Clause (Var (n i) q) => c r.1)
    (x := fun r => r.2) (arg e c)

/-- Recover the endpoint colour by a scan, with both selector bits
handled separately. No code is given the assignment as an oracle. -/
theorem initial (sw : Selector.Switch) (w : Time e (fun i => letters (s i)))
    (a : Time e (fun i => ident (x i))) :
    Time e (fun i => truth (encode (Words.initial (s i).get,sw) (x i))) := by
  let one := fun i j => (Sum.inl (.inl (j,(s i).get j)) : Var (n i) q)
  have atSite := arg e (fun i => symbol (n := n i+1))
  have v := atSite.letter ((w.lift _).readLetter atSite)
  have found := w.vectorLength.indices.any
    (fun i j => decide (one i j = x i)) (is (I := (i : I) × Fin (n i+1))
      (c := fun r => ident (m := n r.1) (q := q))
      (x := fun r => one r.1 r.2) (y := fun r => x r.1) (fun _ => ident_inj) v (a.lift _))
  have sel (b : Bool) : Time e (fun i => truth (decide (x i = .inr b))) :=
    is (c := fun i => ident (m := n i) (q := q)) (x := x) (y := fun _ => .inr b)
      (fun _ => ident_inj) a (.const _ (Codec.key.bits (.switch b)))
  apply (found.or (((sel false).and (.const _ (truth sw.1))).or
    ((sel true).and (.const _ (truth sw.2))))).eq
  intro i
  apply congrArg truth
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,
    one,listed,true_and]
  rcases x i with (⟨j,c⟩|j)|(_|_) <;>
    simp [encode,Words.initial,Words.hat,base,Weighted.encode,Weighted.sel]
  exact eq_comm

#print axioms formula
#print axioms repeated
#print axioms initial
end Time
end Exchange.FixedCeiling.BitMachine
