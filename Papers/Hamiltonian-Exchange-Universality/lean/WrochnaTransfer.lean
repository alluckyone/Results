import WrochnaStream

namespace Exchange.Rewriting
open FixedCeiling

variable {α : Type} [Book α] [DecidableEq α]

def columns (u v : List α) : List (Column (Book.size α)) :=
  (u.map Book.index).zip (v.map Book.index)

private def token (i : Fin (Book.size α)) : Split.Token α :=
  .plain (Book.read i)

private def left (p : Option (Column (Book.size α))) : Option (Split.Token α) :=
  p.map fun c => token c.1

private def right (p : Option (Column (Book.size α))) : Option (Split.Token α) :=
  p.map fun c => token c.2

def frame (α : Type) [Book α] [DecidableEq α] : Frame (Book.size α) (width α) :=
  ⟨fun p => (Book.index (Gates.dot (left p)),Book.index (Gates.dot (right p))),
   fun p c => (Book.index (Gates.bar (left p) (left c)),Book.index (Gates.bar (right p) (right c)))⟩

private theorem stream_tail {u v : List α} (eq : u.length = v.length)
    (p : Option (Column (Book.size α))) :
    (frame α).tail p (columns u v) =
      ((Gates.row (left p) (u.map Split.Token.plain)).map Book.index).zip
        ((Gates.row (right p) (v.map Split.Token.plain)).map Book.index) := by
  induction u generalizing p v with
  | nil => cases v with
    | nil => rfl
    | cons => simp at eq
  | cons a u ih =>
    cases v with
    | nil => simp at eq
    | cons b v =>
      have len := Nat.succ.inj eq
      change (frame α).tail p ((Book.index a,Book.index b)::columns u v) = _
      rw [Frame.tail,ih len]
      simp only [frame,left,right,token,Option.map,Book.read_index,List.map_cons,
        Gates.row,List.zip_cons_cons]

theorem stream {u v : List α} (eq : u.length = v.length) :
    (frame α).output (columns u v) = (encode u).zip (encode v) := by
  rw [Frame.output,stream_tail eq]
  rfl

theorem generate (R : Rules α) (g : Generator (Book.size α)) (x : List Bool)
    {u v : List α} (eq : u.length = v.length)
    (h : g.machine.emit (g.fuel x) (g.machine.start x) = some (columns u v)) :
    ∃ z, ((frame α).generator g).source (H R) x = some z ∧
      z.length = 2*u.length+3 ∧ (z.yes ↔ Derive R u v) := by
  rw [Generator.source,(frame α).emit h,stream eq,Option.some_bind]
  exact source R eq

/-- Hardness of contextual pair rewriting under clocked reductions.
No digraph, word legality or one-site restriction occurs here. -/
def Hard (R : Rules α) :=
  ∀ L, StackPSpace L → ∃ g : Generator (Book.size α), ∀ x,
    ∃ u v : List α, u.length = v.length ∧
      g.machine.emit (g.fuel x) (g.machine.start x) = some (columns u v) ∧
      (Derive R u v ↔ L x)

theorem Hard.words {R : Rules α} (hard : Hard R) (L : Language) (h : StackPSpace L) :
    ∃ g : Generator (width α), ∀ x, ∃ z, g.source (H R) x = some z ∧ (z.yes ↔ L x) := by
  obtain ⟨g,works⟩ := hard L h
  refine ⟨(frame α).generator g,fun x => ?_⟩
  obtain ⟨u,v,len,e,yes⟩ := works x
  obtain ⟨z,p,_,a⟩ := generate R g x len e
  exact ⟨z,p,a.trans yes⟩

theorem wrochna_of_rewriting {R : Rules α} (hard : Hard R) : Wrochna :=
  ⟨_,H R,hard.words⟩

#print axioms stream
#print axioms generate
#print axioms wrochna_of_rewriting
end Exchange.Rewriting
