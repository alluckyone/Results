import Options
import Violations

namespace Exchange

def indices (n : Nat) := List.ofFn (fun i : Fin n => i)

theorem listed {n : Nat} (i : Fin n) : i ∈ indices n := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem distinct_indices (n : Nat) : (indices n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _ _ lt
  simp only [indices,List.getElem_ofFn,ne_eq,Fin.mk.injEq]
  omega

variable {α β : Type}

theorem distinct_map {f : α → β} {xs : List α} (inj : ∀ x y, f x = f y → x = y)
    (h : xs.Nodup) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (inj _ _ e)) h)

theorem lower_card {xs ys : List α} (h : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    have m := sub x (by simp)
    have l := ih (ys := ys.erase x) b (fun y hy =>
      (List.mem_erase_of_ne (show y ≠ x from fun e => a (e ▸ hy))).mpr
        (sub y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem m] at l
    cases ys <;> simp_all

theorem enumerate (fin : FiniteSites α) : ∃ xs : List α, xs.Nodup ∧ ∀ x, x ∈ xs := by
  classical
  obtain ⟨xs,h⟩ := fin
  suffices ∃ ys : List α, ys.Nodup ∧ ∀ x ∈ xs, x ∈ ys by
    obtain ⟨ys,d,m⟩ := this
    exact ⟨ys,d,fun x => m x (h x)⟩
  clear h
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,d,m⟩ := ih
    by_cases e : x ∈ ys
    · exact ⟨ys,d,List.forall_mem_cons.mpr ⟨e,m⟩⟩
    · exact ⟨x::ys,List.nodup_cons.mpr ⟨e,d⟩,List.forall_mem_cons.mpr
        ⟨by simp,fun i h => List.mem_cons_of_mem _ (m i h)⟩⟩

theorem finite_sigma {f : α → Type} (fin : FiniteSites α) (each : ∀ a, FiniteSites (f a)) :
    FiniteSites (Sigma f) := by
  obtain ⟨xs,h⟩ := fin
  refine ⟨xs.flatMap fun a => (Classical.choose (each a)).map (Sigma.mk a),?_⟩
  rintro ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨i,h i,List.mem_map.mpr
    ⟨j,Classical.choose_spec (each i) j,rfl⟩⟩

abbrev Occ (m : Nat) (width : Fin (m+1) → Nat) :=
  (j : Fin (m+1)) × Fin (width j+1)
abbrev Box {ι : Type} (size : ι → Nat) := (i : ι) × Fin (size i+1)

def signed {ι : Type} {size : ι → Nat} (sign : ∀ i, Options.Signs (size i))
    (b : Box size) := (b.1, sign b.1 b.2)

/-- Two names for every box: occurrence and pass, or variable and
position in its fusion order. All indices start at zero; `m`, `width`
and `size` store last indices, so rows and variable lists are nonempty. -/
structure Network (ι : Type) where
  m : Nat
  width : Fin (m+1) → Nat
  size : ι → Nat
  sign : ∀ i, Options.Signs (size i)
  box : Occ m width × Bool → Box size
  loc : Box size → Occ m width × Bool
  locate : ∀ p, loc (box p) = p
  place : ∀ b, box (loc b) = b
  paired : ∀ o, signed sign (box (o,false)) = signed sign (box (o,true))

namespace Network
open Options
variable {ι : Type} (G : Network ι)

abbrev Row := Fin (G.m+1)
abbrev Pos := Occ G.m G.width
abbrev Socket := (i : ι) × Pin (G.size i)
abbrev Port := Vertex G.size

def lit (o : G.Pos) := signed G.sign (G.box (o,false))
def clause (j : G.Row) : Clause ι := (indices (G.width j+1)).map fun i => G.lit ⟨j,i⟩
def formula : CNF ι := (indices (G.m+1)).map G.clause

theorem literal (o : G.Pos) (b : Bool) : signed G.sign (G.box (o,b)) = G.lit o := by
  cases b
  · rfl
  · exact (G.paired o).symm

def input (w : G.Socket) : G.Port := ⟨w.1,.inl w.2⟩
def output (w : G.Socket) : G.Port := ⟨w.1,.inr w.2⟩
def point (o : G.Pos) (b s : Bool) : G.Socket :=
  let p := G.box (o,b)
  ⟨p.1,.box p.2 s⟩

def forward {n : Nat} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val < n then ⟨i.val+1,by omega⟩ else 0
def backward {n : Nat} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val = 0 then Fin.last n else ⟨i.val-1,by omega⟩

@[simp] theorem fb {n : Nat} (i : Fin (n+1)) : forward (backward i) = i := by
  cases i using Fin.cases <;> simp [backward,forward,Fin.ext_iff]

@[simp] theorem bf {n : Nat} (i : Fin (n+1)) : backward (forward i) = i := by
  cases i using Fin.lastCases <;> simp [forward,backward,Fin.ext_iff]

@[simp] theorem forward_cast {n : Nat} (i : Fin n) : forward i.castSucc = i.succ := by
  simp [forward,Fin.ext_iff]

@[simp] theorem forward_last (n : Nat) : forward (Fin.last n) = 0 := by simp [forward]

def roll (o : G.Pos) : G.Pos := ⟨o.1,forward o.2⟩
def undo (o : G.Pos) : G.Pos := ⟨o.1,backward o.2⟩

@[simp] theorem roll_undo (o : G.Pos) : G.roll (G.undo o) = o := by simp [roll,undo]
@[simp] theorem undo_roll (o : G.Pos) : G.undo (G.roll o) = o := by simp [roll,undo]

/-- Reroute exactly the main A wraps to the next clause. -/
def splice (f : G.Row → G.Row) (o : G.Pos) : G.Pos :=
  if o.2.val = 0 then ⟨f o.1,0⟩ else o

private theorem cancel (f g : G.Row → G.Row) (e : ∀ j, f (g j) = j) (o : G.Pos) :
    G.splice f (G.splice g o) = o := by
  rcases o with ⟨j,i⟩
  by_cases h : i.val = 0
  · obtain rfl : i = 0 := Fin.ext h
    change (⟨f (g j),0⟩ : G.Pos) = ⟨j,0⟩
    rw [e]
  · unfold splice
    rw [if_neg h,if_neg h]

abbrev Address := (G.Pos × Bool) × Bool

def send : G.Address → G.Address
  | ((o,false),false) => ((G.splice forward (G.roll o),false),false)
  | ((o,true),false) => ((G.undo o,true),false)
  | ((o,false),true) => ((o,true),true)
  | ((o,true),true) => ((G.roll o,false),true)

def receive : G.Address → G.Address
  | ((o,false),false) => ((G.undo (G.splice backward o),false),false)
  | ((o,true),false) => ((G.roll o,true),false)
  | ((o,false),true) => ((G.undo o,true),true)
  | ((o,true),true) => ((o,false),true)

def route (f : G.Address → G.Address) : G.Socket → G.Socket
  | ⟨i,.joint j⟩ => ⟨i,.joint j⟩
  | ⟨i,.box j s⟩ =>
    let a := f (G.loc ⟨i,j⟩,s)
    G.point a.1.1 a.1.2 a.2

def wire := G.route G.send
def source := G.route G.receive

theorem box_eta (b : Box G.size) : (⟨b.1,b.2⟩ : Box G.size) = b := rfl

theorem at_point (f : G.Address → G.Address) (o : G.Pos) (b s : Bool) :
    G.route f (G.point o b s) =
      let a := f ((o,b),s); G.point a.1.1 a.1.2 a.2 := by
  simp only [route,point,G.box_eta,G.locate]
  rw [G.locate]

private theorem inverse (f g : G.Address → G.Address) (e : ∀ p, f (g p) = p) (w : G.Socket) :
    G.route f (G.route g w) = w := by
  rcases w with ⟨i,⟨j,s⟩|j⟩
  · rw [route,at_point]
    simp only [Prod.eta,e,point,G.place]
    rw [e]
    change (⟨(G.box (G.loc ⟨i,j⟩)).1,.box (G.box (G.loc ⟨i,j⟩)).2 s⟩ : G.Socket) = _
    rw [G.place]
  · rfl

@[simp] theorem wire_source (w : G.Socket) : G.wire (G.source w) = w := by
  apply G.inverse
  rintro ⟨⟨o,(_|_)⟩,(_|_)⟩ <;>
    simp only [send,receive,roll_undo,undo_roll,G.cancel forward backward fb]

@[simp] theorem source_wire (w : G.Socket) : G.source (G.wire w) = w := by
  apply G.inverse
  rintro ⟨⟨o,(_|_)⟩,(_|_)⟩ <;>
    simp only [send,receive,roll_undo,undo_roll,G.cancel backward forward bf]

#print axioms wire_source
#print axioms source_wire

end Network
end Exchange
