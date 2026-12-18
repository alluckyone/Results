import WrochnaVirtual

namespace Exchange.Rewriting.Universal
open Virtual

/- Programs are nested tables: state, left top, right top. A mark
ends a row of the corresponding level. An entry pushes the replacement
codes, then either halts or rewinds the table for another lookup. -/
inductive Token where
  | mark (t : Register)
  | insert (t : Register) (b : Bool)
  | again
  | halt (b : Bool)
  deriving DecidableEq

instance : Book Token :=
  Book.image (α := Option Bool ⊕ Register × Option Bool) (fun
    | .inl none => .again
    | .inl (some b) => .halt b
    | .inr (t,none) => .mark t
    | .inr (t,some b) => .insert t b) (by
      rintro (t|⟨t,b⟩|_|b)
      · exact ⟨.inr (t,none),rfl⟩
      · exact ⟨.inr (t,some b),rfl⟩
      · exact ⟨.inl none,rfl⟩
      · exact ⟨.inl (some b),rfl⟩)

abbrev Value := Bool ⊕ Token
abbrev Count := Fin (Book.size Token+1)

inductive State where
  | load (n : Count)
  | stash (a : Token)
  | copy
  | remember (b : Bool)
  | bottom (t : Register)
  | unwind
  | delimiter (b : Bool)
  | extend (b : Bool)
  | select (t : Register)
  | skip (t : Register)
  | saveSkip (t : Register) (a : Token)
  | execute
  | save (a : Token)
  | push (t : Register) (b : Bool)
  | rewind
  | reset (a : Token)
  | stop (b : Bool)
  deriving DecidableEq

instance : Book State :=
  ⟨[.copy,.unwind,.execute,.rewind] ++ Book.all.map State.load ++
    Book.all.map State.stash ++ Book.all.map State.remember ++ Book.all.map State.bottom ++
    Book.all.map State.delimiter ++ Book.all.map State.extend ++ Book.all.map State.select ++
    Book.all.map State.skip ++ Book.all.map (fun (i,x) => State.saveSkip i x) ++
    Book.all.map State.save ++ Book.all.map (fun (i,x) => State.push i x) ++
    Book.all.map State.reset ++ Book.all.map State.stop,
    by intro i; cases i <;> simp [Book.mem]⟩

def advance : Register → State
  | .pc => .select .left
  | .left => .select .right
  | .right => .execute

def action : Token → State
  | .insert t b => .push t b
  | .again => .rewind
  | .halt b => .stop b
  | .mark _ => .stop false

def code : State → Op State Value
  | .load n => .pull .source fun
    | some (.inl true) =>
      if h : n.val < Book.size Token then .load ⟨n.val+1,by omega⟩ else .stop false
    | some (.inl false) =>
      if h : n.val = 0 then .copy else .stash (Book.read ⟨n.val-1,by omega⟩)
    | _ => .stop false
  | .stash a => .push .table (.inr a) (.load 0)
  | .copy => .pull .source fun
    | some (.inl b) => .remember b
    | none => .bottom .pc
    | _ => .stop false
  | .remember b => .push .buffer (.inl b) .copy
  | .bottom t => .push (.data t) (.inl false) (match t with
    | .pc => .bottom .left
    | .left => .bottom .right
    | .right => .unwind)
  | .unwind => .pull .buffer fun
    | some (.inl b) => .delimiter b
    | none => .select .pc
    | _ => .stop false
  | .delimiter b => .push (.data .right) (.inl false) (.extend b)
  | .extend b => .push (.data .right) (.inl true) (if b then .extend false else .unwind)
  | .select t => .pull (.data t) fun
    | some (.inl b) => if b then .skip t else advance t
    | _ => .stop false
  | .skip t => .pull .table fun
    | some (.inr a) => .saveSkip t a
    | _ => .stop false
  | .saveSkip t a => .push .buffer (.inr a) (if a = .mark t then .select t else .skip t)
  | .execute => .pull .table fun
    | some (.inr a) => .save a
    | _ => .stop false
  | .save a => .push .buffer (.inr a) (action a)
  | .push t b => .push (.data t) (.inl b) .execute
  | .rewind => .pull .buffer fun
    | some (.inr a) => .reset a
    | none => .select .pc
    | _ => .stop false
  | .reset a => .push .table (.inr a) .rewind
  | .stop b => .stop b

def interpreter : Controller State Value := ⟨.load 0,Sum.inl,code⟩
abbrev Journey := interpreter.Journey
abbrev Data := Register → List Bool

def triple (i l r : List Bool) : Data
  | .pc => i
  | .left => l
  | .right => r

def add (t : Register) (u : List Bool) (D : Data) : Data :=
  fun i => if i = t then u ++ D i else D i

@[simp] theorem add_nil (t : Register) (D : Data) : add t [] D = D := by
  funext i; simp [add]

theorem add_add (t : Register) (u v : List Bool) (D : Data) :
    add t u (add t v D) = add t (u ++ v) D := by
  funext i; by_cases h : i = t <;> simp [add,h]

@[simp] theorem add_pc (u i l r : List Bool) :
    add .pc u (triple i l r) = triple (u ++ i) l r := by funext t; cases t <;> rfl

@[simp] theorem add_left (u i l r : List Bool) :
    add .left u (triple i l r) = triple i (u ++ l) r := by funext t; cases t <;> rfl

@[simp] theorem add_right (u i l r : List Bool) :
    add .right u (triple i l r) = triple i l (u ++ r) := by funext t; cases t <;> rfl

/-- `p` is the unscanned suffix; `s` is the prefix already passed,
stored backwards. -/
def loaded (p s : List Token) (D : Data) : Bank Value
  | .source => []
  | .table => p.map .inr
  | .buffer => s.reverse.map .inr
  | .data t => (D t).map .inl

variable (p s : List Token) (D : Data)

private theorem pull_table (a : Token) : pop (loaded (a::p) s D) .table = loaded p s D := by
  funext i; cases i <;> rfl

private theorem save_buffer (a : Token) :
    put (loaded p s D) .buffer (.inr a) = loaded p (s ++ [a]) D := by
  funext i; cases i <;> simp [put,loaded]

private theorem pull_data (t : Register) (b : Bool) (xs : List Bool) :
    pop (loaded p s (add t (b::xs) D)) (.data t) = loaded p s (add t xs D) := by
  funext i; cases i with
  | data i => by_cases h : i = t <;> simp [pop,loaded,add,h]
  | _ => rfl

theorem test (t : Register) (b : Bool) (xs : List Bool) :
    Journey (.select t) (loaded p s (add t (b::xs) D))
      (if b then .skip t else advance t) (loaded p s (add t xs D)) 1 := by
  apply Controller.Journey.one
  simp only [Controller.act,interpreter,code,pull_data]
  simp [loaded,add]

theorem skip_one (t : Register) (a : Token) :
    Journey (.skip t) (loaded (a::p) s D) (if a = .mark t then .select t else .skip t)
      (loaded p (s ++ [a]) D) 2 := by
  have x : Journey (.skip t) (loaded (a::p) s D) (.saveSkip t a) (loaded p s D) 1 :=
    Controller.Journey.one (by simp only [Controller.act,interpreter,code,pull_table]; rfl)
  exact x.trans (Controller.Journey.one
    (by simp only [Controller.act,interpreter,code,save_buffer]))

theorem execute_one (a : Token) :
    Journey .execute (loaded (a::p) s D) (action a) (loaded p (s ++ [a]) D) 2 := by
  have x : Journey .execute (loaded (a::p) s D) (.save a) (loaded p s D) 1 :=
    Controller.Journey.one (by simp only [Controller.act,interpreter,code,pull_table]; rfl)
  exact x.trans (Controller.Journey.one
    (by simp only [Controller.act,interpreter,code,save_buffer]))

theorem push (t : Register) (b : Bool) :
    Journey (.push t b) (loaded p s D) .execute (loaded p s (add t [b] D)) 1 := by
  apply Controller.Journey.one
  suffices put (loaded p s D) (.data t) (.inl b) = loaded p s (add t [b] D) by
    simp only [Controller.act,interpreter,code,this]
  funext i; cases i with
  | data i => by_cases h : i = t <;> simp [put,loaded,add,h]
  | _ => rfl

theorem rewind_one (a : Token) :
    Journey .rewind (loaded p (s ++ [a]) D) .rewind (loaded (a::p) s D) 2 := by
  have e : pop (loaded p (s ++ [a]) D) .buffer = loaded p s D := by
    funext i; cases i <;> simp [pop,loaded]
  have x : Journey .rewind (loaded p (s ++ [a]) D) (.reset a) (loaded p s D) 1 := by
    apply Controller.Journey.one
    simp only [Controller.act,interpreter,code,e]
    simp [loaded]
  have f : put (loaded p s D) .table (.inr a) = loaded (a::p) s D := by
    funext i; cases i <;> rfl
  exact x.trans (Controller.Journey.one (by simp only [Controller.act,interpreter,code,f]))

theorem rewound :
    Journey .rewind (loaded p [] D) (.select .pc) (loaded p [] D) 1 := by
  have e : pop (loaded p [] D) .buffer = loaded p [] D := by funext i; cases i <;> rfl
  exact Controller.Journey.one (by simp only [Controller.act,interpreter,code,e]; rfl)

#print axioms execute_one
end Exchange.Rewriting.Universal
