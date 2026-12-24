import Std
open Std
namespace E1Transfer

structure State where
  closed : Nat
  deg : Array Nat
  part : Array Nat
deriving BEq, Hashable, Repr, Inhabited

structure Mask where
  dl : Array Nat
  dr : Array Nat
  edges : Array (Nat × Nat)
deriving Inhabited

def masks (h k : Nat) (wrap : Bool) : Array Mask := Id.run do
  let mut all : Array (Nat × Nat) := #[]
  for i in [:h] do
    for j in [:k] do
      if i=j || (if wrap then j=i+1 else i=j+1) then
        all := all.push (i,j)
  let mut out := #[]
  for m in [:2^all.size] do
    let mut dl := Array.replicate h 0
    let mut dr := Array.replicate k 0
    let mut edges := #[]
    for e in [:all.size] do
      if m.testBit e then
        let (i,j) := all[e]!
        dl := dl.modify i (·+1)
        dr := dr.modify j (·+1)
        edges := edges.push (i,j)
    out := out.push ⟨dl,dr,edges⟩
  return out

def merge (p : Array Nat) (i j : Nat) : Array Nat :=
  let x := p[i]!
  let y := p[j]!
  if x=y then p else p.map (fun l => if l=y then x else l)

def canon (p : Array Nat) : Array Nat := Id.run do
  let mut seen : Array Nat := #[]
  let mut out : Array Nat := #[]
  for v in p do
    match seen.findIdx? (·==v) with
    | some i => out := out.push i
    | none =>
      out := out.push seen.size
      seen := seen.push v
  return out

abbrev States := HashSet State

def init (a h : Nat) : States := Id.run do
  let mut out : States := {}
  for m in masks a h false do
    let mut p := (List.range (a+h)).toArray
    for (i,j) in m.edges do
      p := merge p i (a+j)
    out := out.insert ⟨0,m.dl++m.dr,canon p⟩
  return out

def step (S : States) (a h k : Nat) (wrap : Bool) : States := Id.run do
  let mut out : States := {}
  let ms := masks h k wrap
  for s in S do
    let n := a+h
    for m in ms do
      if (List.range h).all (fun i => m.dl[i]! + s.deg[a+i]! == 2) then
        let mut p := s.part ++ (List.range k).toArray.map (·+n)
        for (i,j) in m.edges do
          p := merge p (a+i) (n+j)
        let y := p.extract 0 a ++ p.extract n (n+k)
        let mut dead : HashSet Nat := {}
        for i in [a:n] do
          if !y.contains p[i]! then dead := dead.insert p[i]!
        out := out.insert ⟨min 2 (s.closed+dead.size),s.deg.extract 0 a ++ m.dr,canon y⟩
  return out

/-- 0 = no factor, 1 = factor but no tour, 2 = tour. -/
def verdict (S : States) (a h : Nat) : Nat := Id.run do
  let mut v := 0
  let ms := masks h a true
  for s in S do
    for m in ms do
      if (List.range h).all (fun i => m.dl[i]! + s.deg[a+i]! == 2) &&
         (List.range a).all (fun i => m.dr[i]! + s.deg[i]! == 2) then
        let mut p := s.part
        for (i,j) in m.edges do
          p := merge p (a+i) j
        if s.closed=0 && p.all (·==p[0]!) then return 2
        v := 1
  return v

def eqSet (S T : States) : Bool :=
  S.size == T.size && S.toArray.all T.contains

def heights (q j : Nat) (low : Bool) : Array Nat :=
  (List.range 3).toArray.map (fun i => q + if i<j || (i==j && low) then 1 else 0)

def act (S : States) (a h : Nat) (cols : Array Nat) : States :=
  let S := step S a h cols[0]! true
  let S := step S a cols[0]! cols[1]! false
  step S a cols[1]! cols[2]! false

def expected (q j t u : Nat) : Nat :=
  if q=1 then if j=0 && t=0 then 2 else 0
  else if q=2 && j=0 then if t=0 || t=2 || u=0 then 2 else if t%2=1 then 0 else 1
  else if q=2 && j=1 then if t%2=1 || u=1 then 2 else if u%2=1 then 1 else 0
  else if q=3 && j=1 then if t%2=1 || u%2=1 then 2 else 0
  else if t%2=0 || u%2=0 then 2 else 0

/-- The orbit of a repeated triple. State sets 6 and 8 must coincide.
The last column height is also checked by the caller. -/
def orbit (S : States) (a h : Nat) (cols : Array Nat) : Array States := Id.run do
  let mut curr := S
  let mut prevH := h
  let mut out := #[S]
  for _ in [:8] do
    curr := act curr a prevH cols
    out := out.push curr
    prevH := cols[2]!
  return out

def verify : IO Unit := do
  let mut count := 0
  for q in [1:4] do
    for j in [:3] do
      let a := q + if j>=1 then 1 else 0
      let h := q + if j=2 then 1 else 0
      let lo := heights q j true
      let hi := heights q j false
      let S := init a h
      let xs := orbit S a h lo
      if !eqSet xs[6]! xs[8]! then throw (IO.userError s!"t period {q} {j}")
      let mut mx := 0
      let mut ct := 0
      for t in [:8] do
        let ht := if t=0 then h else lo[2]!
        let ys := orbit xs[t]! a ht hi
        if !eqSet ys[6]! ys[8]! then throw (IO.userError s!"u period {q} {j} {t}")
        for u in [:8] do
          if t+u≥3 && !(j=2 && u=0) then
            let hu := if u=0 then ht else hi[2]!
            let v := verdict ys[u]! a hu
            if v≠expected q j t u then throw (IO.userError s!"table {q} {j} {t} {u}: {v}")
            count := count+1
            ct := ct+1
            mx := max mx ys[u]!.size
      IO.println s!"q={q}, j={j}: t period 6/2 and all u periods 6/2; {ct} verdicts, max states {mx}"
  IO.println s!"All {count} reduced words checked."

end E1Transfer
def main : IO Unit := E1Transfer.verify
