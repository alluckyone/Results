import WrochnaProjection
import Transfer

namespace Exchange.Rewriting
open WordCNF FixedCeiling

private theorem vector_contents {α : Type} {n : Nat} {x : List α} (h : x.toArray.size = n) :
    List.ofFn (Vector.get (⟨x.toArray,h⟩ : Vector α n)) = x := by
  apply List.ext_getElem (by simpa using h.symm)
  intro i hi hx
  simp only [List.getElem_ofFn,Vector.get,Vector.toArray_mk,List.getElem_toArray]
  rfl

private theorem parse_zip {q : Nat} {H : Digraph q} {x y : List (Fin q)}
    (pos : 0 < x.length) (eq : x.length = y.length)
    (a : Chain (fun i j => H i j = true) x) (b : Chain (fun i j => H i j = true) y) :
    ∃ z, Source.parse H (x.zip y) = some z ∧ List.ofFn z.start.get = x ∧
      List.ofFn z.target.get = y := by
  cases e : x.zip y with
  | nil =>
    have := congrArg List.length e
    rw [List.length_zip,List.length_nil] at this
    omega
  | cons p ps =>
    let s : Vector _ (ps.length+1) := ⟨((p::ps).map Prod.fst).toArray,by simp⟩
    let t : Vector _ (ps.length+1) := ⟨((p::ps).map Prod.snd).toArray,by simp⟩
    have left : List.ofFn s.get = x := by
      unfold s
      rw [vector_contents,← e,List.map_fst_zip (by omega)]
    have right : List.ofFn t.get = y := by
      unfold t
      rw [vector_contents,← e,List.map_snd_zip (by omega)]
    have check : (Source.check H s && Source.check H t) = true := by
      rw [Bool.and_eq_true,Source.check_iff,Source.check_iff,legal_list,legal_list,left,right]
      exact ⟨a,b⟩
    rw [Source.parse,dif_pos check]
    exact ⟨_,rfl,left,right⟩

abbrev Alphabet (α : Type) := Gates.Letter (Split.Token α)
abbrev width (α : Type) [Book α] := Book.size (Alphabet α)

variable {α : Type} [Book α] [DecidableEq α]

noncomputable def H (R : Rules α) : Digraph (width α) := Book.graph (Gates.arc (Split.rules R))

def encode (u : List α) : List (Fin (width α)) :=
  (Gates.write (u.map Split.Token.plain)).map Book.index

theorem encode_length (u : List α) : (encode u).length = 2*u.length+3 := by
  simp [encode,Gates.length]

theorem encode_valid (R : Rules α) (u : List α) :
    Chain (fun a b => H R a b = true) (encode u) :=
  (Gates.valid (Split.rules R) _).map Book.index
    (fun a b e => by simpa [H,Book.edge] using e)

/-- A single fixed table per rule system, independent of word length.
There is no promise about intermediate words other than legality. -/
theorem reach_iff (R : Rules α) {u v : List α} {n : Nat} {s t : Word n (width α)}
    (a : List.ofFn s = encode u) (b : List.ofFn t = encode v) :
    Reach (legal (H R)) One s t ↔ Derive R u v :=
  (Book.correspondence a b).trans
    ((Gates.guarded_words (Split.guarded R) _ _).trans (Split.exact_rewriting R u v))

theorem source (R : Rules α) {u v : List α} (eq : u.length = v.length) :
    ∃ z, Source.parse (H R) ((encode u).zip (encode v)) = some z ∧
      z.length = 2*u.length+3 ∧ (z.yes ↔ Derive R u v) := by
  obtain ⟨z,e,a,b⟩ := parse_zip (by rw [encode_length]; omega)
    (by rw [encode_length,encode_length,eq]) (encode_valid R u) (encode_valid R v)
  have len := congrArg List.length a
  rw [List.length_ofFn,encode_length] at len
  exact ⟨z,e,len,reach_iff R a b⟩

#print axioms encode_length
#print axioms encode_valid
#print axioms reach_iff
#print axioms source
end Exchange.Rewriting
