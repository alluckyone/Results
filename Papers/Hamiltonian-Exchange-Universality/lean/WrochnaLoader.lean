import WrochnaSimulation

namespace Exchange.Rewriting.Universal
open Virtual FixedCeiling

/- The binary prefix lists program tokens in reverse order. Their
nonempty unary codes leave a single zero available as an end marker. -/
def bits (a : Token) := unary ((Book.index a).val+1)
def program (M : Machine 0) := (table M).reverse.flatMap bits ++ [false]

private def stage (x : List Bool) (p : List Token) (s : List Bool) (D : Data) : Bank Value
  | .source => x.map .inl
  | .table => p.map .inr
  | .buffer => s.map .inl
  | .data t => (D t).map .inl

private def blank := triple [] [] []
private def start (x : List Bool) (p : List Token) := stage x p [] blank

variable (x : List Bool) (p : List Token)

private theorem source_pop (b : Bool) (s : List Bool) (D : Data) :
    pop (stage (b::x) p s D) .source = stage x p s D := by
  funext i; cases i <;> rfl

private theorem more (j : Count) (h : j.val < Book.size Token) :
    Journey (.load j) (start (true::x) p)
      (.load ⟨j.val+1,by omega⟩) (start x p) 1 := by
  apply Controller.Journey.one
  simp only [Controller.act,interpreter,code,start,source_pop]
  simp [stage,h]

private theorem count (n : Nat) (j : Count) (h : j.val+n ≤ Book.size Token) :
    Journey (.load j) (start (List.replicate n true ++ x) p)
      (.load ⟨j.val+n,by omega⟩) (start x p) n := by
  induction n generalizing j with
  | zero => exact Controller.Journey.refl
  | succ n ih =>
    let k : Count := ⟨j.val+1,by omega⟩
    have a := more (List.replicate n true ++ x) p j (by omega)
    have g := ih k (by unfold k; simp; omega)
    have e : (⟨k.val+n,by unfold k; simp; omega⟩ : Count) =
        ⟨j.val+(n+1),by omega⟩ := Fin.ext (by unfold k; simp; omega)
    rw [e] at g
    rw [List.replicate_succ,List.cons_append]
    exact (a.trans g).grow (by omega)

private theorem load_one (a : Token) :
    Journey (.load 0) (start (bits a ++ x) p) (.load 0) (start x (a::p))
      ((bits a).length+1) := by
  let i := Book.index a
  let k : Count := ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩
  have first : Journey (.load 0) (start (List.replicate (i.val+1) true ++ false :: x) p)
      (.load k) (start (false::x) p) (i.val+1) := by
    simpa [k] using count (false::x) p (i.val+1) 0 (by simp; omega)
  have second : Journey (.load k) (start (false::x) p) (.stash a) (start x p) 1 := by
    apply Controller.Journey.one
    simp only [Controller.act,interpreter,code,start,source_pop]
    simp [stage,k,i]
  have push : put (start x p) .table (.inr a) = start x (a::p) := by
    funext j; cases j <;> rfl
  have third : Journey (.stash a) (start x p) (.load 0) (start x (a::p)) 1 :=
    Controller.Journey.one (by simp only [Controller.act,interpreter,code,push])
  simpa [bits,unary,i] using (first.trans second).trans third

private theorem load (u : List Token) :
    Journey (.load 0) (start (u.flatMap bits ++ false::x) p) .copy (start x (u.reverse ++ p))
      ((u.flatMap bits).length + u.length + 1) := by
  induction u generalizing p with
  | nil =>
    apply Controller.Journey.one
    simp only [Controller.act,interpreter,code,start,List.flatMap_nil,List.reverse_nil,
      List.nil_append,source_pop]
    rfl
  | cons a u ih =>
    rw [List.flatMap_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append,List.length_append,List.length_cons,
      show (bits a).length + (u.flatMap bits).length + (u.length+1) + 1 =
        (bits a).length+1+((u.flatMap bits).length+u.length+1) by omega]
    exact (load_one _ p a).trans (ih (a::p))

private theorem copy (s : List Bool) :
    Journey .copy (stage x p s blank) (.bottom .pc) (stage [] p (x.reverse ++ s) blank)
      (2*x.length+1) := by
  induction x generalizing s with
  | nil =>
    have eq : pop (stage [] p s blank) .source = stage [] p s blank := by
      funext j; cases j <;> rfl
    exact Controller.Journey.one (by simp only [Controller.act,interpreter,code,eq]; rfl)
  | cons b x ih =>
    have a : Journey .copy (stage (b::x) p s blank) (.remember b) (stage x p s blank) 1 :=
      Controller.Journey.one (by simp only [Controller.act,interpreter,code,source_pop]; rfl)
    have eq : put (stage x p s blank) .buffer (.inl b) = stage x p (b::s) blank := by
      funext j; cases j <;> rfl
    have g : Journey (.remember b) (stage x p s blank) .copy (stage x p (b::s) blank) 1 :=
      Controller.Journey.one (by simp only [Controller.act,interpreter,code,eq])
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    exact (a.trans g).trans (ih (b::s))

private theorem put_data (t : Register) (b : Bool) (s : List Bool) (D : Data) :
    put (stage [] p s D) (.data t) (.inl b) = stage [] p s (add t [b] D) := by
  funext j; cases j with
  | data i => by_cases e : i = t <;> simp [put,stage,add,e]
  | _ => rfl

private def piles (r : List Bool) := triple [false] [false] r

private theorem bottoms (s : List Bool) :
    Journey (.bottom .pc) (stage [] p s blank) .unwind (stage [] p s (piles [false])) 3 := by
  have a : Journey (.bottom .pc) (stage [] p s blank)
      (.bottom .left) (stage [] p s (triple [false] [] [])) 1 := by
    apply Controller.Journey.one
    simp [Controller.act,interpreter,code,blank,put_data]
  have b : Journey (.bottom .left) (stage [] p s (triple [false] [] []))
      (.bottom .right) (stage [] p s (triple [false] [false] [])) 1 := by
    apply Controller.Journey.one
    simp [Controller.act,interpreter,code,put_data]
  exact (a.trans b).trans (Controller.Journey.one
    (by simp [Controller.act,interpreter,code,put_data,piles]))

private def data (b : Bool) := unary (if b then 2 else 1)

private theorem unwind_one (s r : List Bool) (b : Bool) :
    Journey .unwind (stage [] p (b::s) (piles r)) .unwind
      (stage [] p s (piles (data b ++ r))) 4 := by
  have eq : pop (stage [] p (b::s) (piles r)) .buffer = stage [] p s (piles r) := by
    funext i; cases i <;> rfl
  have first : Journey .unwind (stage [] p (b::s) (piles r))
      (.delimiter b) (stage [] p s (piles r)) 1 :=
    Controller.Journey.one (by simp only [Controller.act,interpreter,code,eq]; rfl)
  have next : Journey (.delimiter b) (stage [] p s (piles r))
      (.extend b) (stage [] p s (piles (false::r))) 1 :=
    Controller.Journey.one (by simp [Controller.act,interpreter,code,piles,put_data])
  have more (u : List Bool) (a : Bool) :
      Journey (.extend a) (stage [] p s (piles u))
        (if a then .extend false else .unwind) (stage [] p s (piles (true::u))) 1 :=
    Controller.Journey.one (by simp [Controller.act,interpreter,code,piles,put_data])
  have h := (first.trans next).trans (more _ b)
  cases b with
  | false => exact h.grow (by decide)
  | true => exact h.trans (more _ false)

private theorem unwind (s r : List Bool) :
    Journey .unwind (stage [] p s (piles r)) (.select .pc)
      (loaded p [] (piles (s.reverse.flatMap data ++ r))) (4*s.length+1) := by
  induction s generalizing r with
  | nil =>
    have eq : pop (stage [] p [] (piles r)) .buffer = loaded p [] (piles r) := by
      funext i; cases i <;> rfl
    exact Controller.Journey.one (by simp only [Controller.act,interpreter,code,eq]; rfl)
  | cons b s ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc,List.length_cons,
      show 4*(s.length+1)+1 = 4+(4*s.length+1) by omega]
    exact (unwind_one p s r b).trans (ih _)

private theorem raw :
    interpreter.view (x.map .inl) = start x [] := by
  induction x with
  | nil => funext i; rcases i with _|_|_|(_|_|_) <;> rfl
  | cons b x ih =>
    rw [List.map_cons,Controller.view,ih]
    funext i; cases i <;> rfl

private theorem entry (M : Machine 0) :
    current (M.start x) = loaded (table M) [] (piles (x.flatMap data ++ [false])) := by
  have e : state M M.initial = [false] := by simp [state,pcs,unary]
  have f : upper M (x.map .inl) = x.flatMap data ++ [false] := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [List.map_cons,head,rest,ih,List.flatMap_cons,List.append_assoc]
      cases b <;> rfl
  simp only [current,Machine.start,e,f,piles]
  rfl

theorem boot (M : Machine 0) :
    Journey interpreter.initial (interpreter.view ((program M ++ x).map .inl))
      (.select .pc) (current (M.start x))
      ((program M).length + (table M).length + 6*x.length+5) := by
  have a := load x [] (table M).reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at a
  have b := copy x (table M) []
  rw [List.append_nil] at b
  have c := bottoms (table M) x.reverse
  have d := unwind (table M) x.reverse [false]
  rw [List.reverse_reverse,List.length_reverse] at d
  rw [raw,entry,program,List.append_assoc,List.singleton_append]
  exact (((a.trans b).trans c).trans d).grow (by
    simp only [List.length_append,List.length_cons,List.length_nil]; omega)

#print axioms boot
end Exchange.Rewriting.Universal
