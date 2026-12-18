import WrochnaPadding
import WrochnaRun
import WrochnaTransfer

namespace Exchange.Rewriting
open FixedCeiling

namespace Tape
variable (M : Machine 0)

private def pair (a b : Letter M) : Column (Book.size (Letter M)) :=
  (Book.index a,Book.index b)

private def bit (b : Bool) : Letter M := cell (some (.inl b))

private def lead (p : List Bool) :=
  [pair M (cell none) (head (.finish true)),pair M (head (.fetch M.initial)) none] ++
    p.map (fun b => pair M (bit M b) none)

private theorem initial (x : List Bool) (n : Nat) :
    input (x.length+3+n) (M.start x) =
      [cell none,head (.fetch M.initial)] ++ x.map (bit M) ++ [cell none] ++
        List.replicate n none := by
  simp [input,Machine.start,layout,stack,cells,pack,cell,head,bit,Function.comp_def]
  rw [show x.length+3+n-(x.length+1+1+1) = n by omega]
  rfl

private theorem final (m n : Nat) :
    goal M (m+3+n) = head (.finish true) :: List.replicate (m+2+n) none := by
  simp [goal,pack,head,show m+3+n-1 = m+2+n by omega]

private theorem align (p x : List Bool) (n : Nat) :
    lead M p ++ x.map (fun b => pair M (bit M b) none) ++ [pair M (cell none) none] ++
      List.replicate n (pair M none none) =
    columns (input ((p++x).length+3+n) (M.start (p++x))) (goal M ((p++x).length+3+n)) := by
  rw [initial,final]
  apply List.zip_of_prod
  · simp [lead,pair,Function.comp_def]
  · simp only [lead,pair,List.map_append,List.map_map,Function.comp_def,List.map_cons,
      List.map_nil,List.map_replicate,List.map_const',List.cons_append,List.nil_append,
      List.length_append]
    rw [List.replicate_append_replicate,← List.replicate_succ',List.replicate_append_replicate,
      show p.length+x.length+2+n = (p.length+x.length+1+n)+1 by omega,List.replicate_succ]

def slots (p x : List Bool) (c d : Nat) := (p++x).length + 3 + Counter.padding c d x.length

/-- A machine-specific rule system and a clocked transducer for
every fixed program prefix and every polynomial space bound. -/
theorem paired (p : List Bool) (c d : Nat) :
    ∃ g : Generator (Book.size (Letter M)), ∀ x,
      ∃ u v : List (Letter M), u.length = slots p x c d ∧ u.length = v.length ∧
        g.machine.emit (g.fuel x) (g.machine.start x) = some (columns u v) ∧
        ∀ b, M.Halts (clock c d x.length) (M.start (p++x)) b →
          (Derive (rules M) u v ↔ b = true) := by
  obtain ⟨g,e⟩ := Counter.generator (lead M p) (fun b => pair M (bit M b) none)
    (pair M (cell none) none) (pair M none none) c d
  refine ⟨g,fun x => ⟨input (slots p x c d) (M.start (p++x)),goal M (slots p x c d),
    ?_,?_,?_,?_⟩⟩
  · rw [slots,initial]; simp; omega
  · rw [slots,initial,final]; simp; omega
  · rw [e,align]; rfl
  · intro b h
    exact run_iff h (by have := Counter.room c d x.length; unfold slots; omega)

theorem words (p : List Bool) (c d : Nat) :
    ∃ g : Generator (width (Letter M)), ∀ x, ∃ z,
      g.source (H (rules M)) x = some z ∧ z.length = 2*slots p x c d+3 ∧
      ∀ b, M.Halts (clock c d x.length) (M.start (p++x)) b → (z.yes ↔ b = true) := by
  obtain ⟨g,h⟩ := paired M p c d
  refine ⟨(frame (Letter M)).generator g,fun x => ?_⟩
  obtain ⟨u,v,n,len,e,a⟩ := h x
  obtain ⟨z,f,size,r⟩ := generate (rules M) g x len e
  exact ⟨z,f,by rw [size,n],fun b halt => r.trans (a b halt)⟩

#print axioms paired
#print axioms words
end Tape

/-- A fixed interpreter for binary programs. The simulation guarantee
concerns halting runs of the two-stack model only. -/
def Interpreter (U : Machine 0) :=
  ∀ (M : Machine 0) (c d : Nat), ∃ (p : List Bool) (a e : Nat), ∀ (x : List Bool) b,
    M.Halts (clock c d x.length) (M.start x) b →
      U.Halts (clock a e x.length) (U.start (p++x)) b

theorem hard_of_interpreter {U : Machine 0} (h : Interpreter U) : Hard (Tape.rules U) := by
  rintro L ⟨M,c,d,decides⟩
  obtain ⟨p,a,e,run⟩ := h M c d
  obtain ⟨g,t⟩ := Tape.paired U p a e
  refine ⟨g,fun x => ?_⟩
  obtain ⟨b,r,y⟩ := decides x
  obtain ⟨u,v,_,len,o,f⟩ := t x
  exact ⟨u,v,len,o,(f b (run x b r)).trans y⟩

theorem wrochna_of_interpreter {U : Machine 0} (h : Interpreter U) : Wrochna :=
  wrochna_of_rewriting (hard_of_interpreter h)

#print axioms hard_of_interpreter
#print axioms wrochna_of_interpreter
end Exchange.Rewriting
