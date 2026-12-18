import Growth

namespace Exchange.FixedCeiling

/-- A decoder must stop exactly at the end of the written record,
including when another record follows. -/
structure Codec (α : Type) where
  bits : α → List Bool
  read : List Bool → Option (α × List Bool)
  hit : ∀ x tail, read (bits x ++ tail) = some (x,tail)

namespace Codec
variable {α β : Type}

def bit : Codec Bool where
  bits b := [b]
  read
    | [] => none
    | b::bs => some (b,bs)
  hit _ _ := rfl

def number : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::bs => some (0,bs)
  | true::bs => (number bs).map (fun (n,t) => (n+1,t))

def unary : Codec Nat where
  bits n := List.replicate n true ++ [false]
  read := number
  hit n tail := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.cons_append,List.cons_append,number,ih]; rfl

def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  bits p := a.bits p.1 ++ b.bits p.2
  read xs := do
    let (x,t) ← a.read xs
    let (y,u) ← b.read t
    return ((x,y),u)
  hit p tail := by simp [List.append_assoc,a.hit,b.hit]

def alt (a : Codec α) (b : Codec β) : Codec (α ⊕ β) where
  bits
    | .inl x => false :: a.bits x
    | .inr y => true :: b.bits y
  read
    | [] => none
    | false::xs => (a.read xs).map fun (x,t) => (.inl x,t)
    | true::xs => (b.read xs).map fun (y,t) => (.inr y,t)
  hit p tail := by cases p <;> simp [a.hit,b.hit]

def via (a : Codec α) (f : β → α) (g : α → β) (h : ∀ x, g (f x) = x) : Codec β where
  bits x := a.bits (f x)
  read xs := (a.read xs).map fun (x,t) => (g x,t)
  hit x tail := by simp [a.hit,h]

variable (a : Codec α)

private def rows : List α → List Bool
  | [] => [false]
  | x::xs => true :: (a.bits x ++ rows xs)

def readRows : Nat → List Bool → Option (List α × List Bool)
  | 0, _ | _, [] => none
  | _+1, false::bs => some ([],bs)
  | t+1, true::bs => do
    let (x,u) ← a.read bs
    let (xs,v) ← readRows t u
    return (x::xs,v)

private theorem row_size (xs : List α) :
    (a.rows xs).length = xs.length+1 + (xs.map fun x => (a.bits x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [rows,List.length_cons,List.length_append,List.map_cons,List.sum_cons,ih]
    omega

private theorem read_rows (xs : List α) (tail : List Bool) (t : Nat) (h : xs.length+1 ≤ t) :
    a.readRows t (a.rows xs ++ tail) = some (xs,tail) := by
  induction xs generalizing t with
  | nil => cases t with
    | zero => omega
    | succ t => rfl
  | cons x xs ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [List.length_cons,Nat.succ_le_succ_iff] at h
      simp [rows,List.append_assoc,readRows,a.hit,ih t h]

/-- Each record has a leading one. A zero terminates the table.
The bit count of the remaining input bounds the parser's recursion. -/
def many : Codec (List α) where
  bits := a.rows
  read xs := a.readRows xs.length xs
  hit xs tail := a.read_rows xs tail _ (by rw [List.length_append,a.row_size]; omega)

theorem lower (xs : List α) : xs.length+1 ≤ (a.many.bits xs).length := by
  simp only [many,row_size]; omega

theorem upper (xs : List α) {w : Nat} (h : ∀ x ∈ xs, (a.bits x).length ≤ w) :
    (a.many.bits xs).length ≤ (w+1)*xs.length+1 := by
  have := Work.sum_bound_mem xs (fun x => (a.bits x).length) h
  simp only [many,row_size,Nat.succ_mul,Nat.mul_comm w xs.length]; omega

def key : Codec Key :=
  ((unary.pair unary).alt (unary.alt bit)).via
    (fun | .letter i j => .inl (i,j) | .flag i => .inr (.inl i) | .switch b => .inr (.inr b))
    (fun | .inl (i,j) => .letter i j | .inr (.inl i) => .flag i | .inr (.inr b) => .switch b)
    (by intro x; cases x <;> rfl)

def pin : Codec PinID :=
  ((unary.pair bit).alt unary).via
    (fun | .box i b => .inl (i,b) | .joint i => .inr i)
    (fun | .inl (i,b) => .box i b | .inr i => .joint i)
    (by intro x; cases x <;> rfl)

def vertex : Codec Label :=
  let a := key.pair pin
  let p := unary.pair unary
  ((a.pair bit).alt ((a.pair p).alt p)).via
    (fun | .port u b => .inl (u,b) | .cable u j i => .inr (.inl (u,j,i))
         | .pad j i => .inr (.inr (j,i)))
    (fun | .inl (u,b) => .port u b | .inr (.inl (u,j,i)) => .cable u j i
         | .inr (.inr (j,i)) => .pad j i)
    (by intro x; cases x <;> rfl)

theorem vertex_bits (v : Label) : (vertex.bits v).length ≤ v.weight + 10 := by
  have kh (x : Key) : (key.bits x).length ≤ x.weight+3 := by
    cases x <;> simp [key,via,alt,pair,bit,unary,Key.weight] <;> omega
  have ph (x : PinID) : (pin.bits x).length ≤ x.weight+3 := by
    cases x <;> simp [pin,via,alt,pair,bit,unary,PinID.weight] <;> omega
  cases v with
  | port u b | cable u _ _ =>
    have := kh u.1
    have := ph u.2
    simp [vertex,via,alt,pair,bit,unary,Label.weight]
    omega
  | pad j i => simp [vertex,via,alt,pair,unary,Label.weight]; omega

def edge := vertex.pair vertex

def packet : Codec (Instance Label) :=
  let e := edge.many
  (vertex.many.pair (e.pair (e.pair (e.pair e)))).via
    (fun I => (I.graph.vs,I.graph.es,I.start,I.goal,I.tour))
    (fun (vs,es,x,y,u) => ⟨⟨vs,es⟩,x,y,u⟩) (fun _ => rfl)

def unpack (bs : List Bool) : Option (Instance Label) :=
  match packet.read bs with
  | some (I,[]) => some I
  | _ => none

theorem roundtrip (I : Instance Label) : unpack (packet.bits I) = some I := by
  have h := packet.hit I []
  rw [List.append_nil] at h
  rw [unpack,h]

#print axioms vertex_bits
#print axioms roundtrip
end Codec
end Exchange.FixedCeiling
