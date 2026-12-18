import WrochnaWords

namespace Exchange.Rewriting
open FixedCeiling Machine

/- Named finite control states are compiled to the existing two-stack
model. Each branch corresponds to one transition, not a macro step. -/
inductive Command (σ : Type) (a q : Nat) where
  | stop
  | step (pc : σ) (left right : Edit (Symbol a)) (write : Option (Column q))

structure Program (σ : Type) (a q : Nat) where
  initial : σ
  code : σ → Option (Symbol a) → Option (Symbol a) → Command σ a q

namespace Program
variable {σ : Type} [Book σ] [DecidableEq σ] {a q : Nat} (P : Program σ a q)

def machine : Machine q :=
  ⟨Book.size σ,a,Book.index P.initial,fun i l r =>
    match P.code (Book.read i) l r with
    | .stop => .halt true
    | .step j x y w => .step (Book.index j) x y w⟩

def run (t : Nat) (i : σ) (l r : List (Symbol a)) :=
  P.machine.emit t ⟨Book.index i,l,r⟩

theorem succ (t) (i : σ) (l r : List (Symbol a)) :
    P.run (t+1) i l r =
      match P.code i l.head? r.head? with
      | .stop => some []
      | .step j x y none => P.run t j (x.apply l) (y.apply r)
      | .step j x y (some w) => (P.run t j (x.apply l) (y.apply r)).map (w :: ·) := by
  unfold run
  rw [Machine.emit,Machine.step]
  simp only [machine,Book.read_index]
  cases P.code i l.head? r.head? with
  | stop => rfl
  | step j x y w => cases w <;> rfl

end Program

/-- A bounded-delay stream transform. At each column, output the
separator from the previous column and then the present site. -/
structure Frame (q r : Nat) where
  site : Option (Column q) → Column r
  gap : Option (Column q) → Option (Column q) → Column r

namespace Frame
variable {q r : Nat} (F : Frame q r)

def tail (p : Option (Column q)) : List (Column q) → List (Column r)
  | [] => [F.gap p none,F.site none]
  | c::cs => F.gap p (some c) :: F.site (some c) :: tail (some c) cs

def output (xs : List (Column q)) := F.site none :: F.tail none xs

inductive Phase (s q : Nat) where
  | start
  | tick (pc : Fin s) (prev : Option (Column q))
  | flush (pc : Fin s) (now : Column q)
  | last
  | done
  deriving DecidableEq

instance {s : Nat} : Book (Phase s q) :=
  Book.image (α := Option (Option (Option (Fin s × (Option (Column q) ⊕ Column q)))))
    (fun
    | none => .start
    | some none => .last
    | some (some none) => .done
    | some (some (some (i,.inl p))) => .tick i p
    | some (some (some (i,.inr c))) => .flush i c) (by
      rintro (_|⟨i,p⟩|⟨i,c⟩|_|_)
      · exact ⟨none,rfl⟩
      · exact ⟨some (some (some (i,.inl p))),rfl⟩
      · exact ⟨some (some (some (i,.inr c))),rfl⟩
      · exact ⟨some none,rfl⟩
      · exact ⟨some (some none),rfl⟩)

def wrap (M : Machine q) : Program (Phase M.states q) M.extra r :=
  ⟨.start,fun state l r =>
    match state with
    | .start => .step (.tick M.initial none) .stay .stay (some (F.site none))
    | .tick i p =>
      match M.code i l r with
      | .halt _ => .step .last .stay .stay (some (F.gap p none))
      | .step j x y none => .step (.tick j p) x y none
      | .step j x y (some c) => .step (.flush j c) x y (some (F.gap p (some c)))
    | .flush i c => .step (.tick i (some c)) .stay .stay (some (F.site (some c)))
    | .last => .step .done .stay .stay (some (F.site none))
    | .done => .stop⟩

private theorem simulate {M : Machine q} {u : M.Config} {t k : Nat} {cs : List (Column q)}
    (p : Option (Column q)) (h : M.emit t u = some cs) (room : 2*t+1 ≤ k) :
    (F.wrap M).run k (.tick u.pc p) u.left u.right = some (F.tail p cs) := by
  induction t generalizing u k cs p with
  | zero => contradiction
  | succ t ih =>
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    rw [e,Nat.add_comm,Program.succ]
    rw [Machine.emit,Machine.step] at h
    cases d : M.code u.pc u.left.head? u.right.head? with
    | halt b =>
      rw [d] at h
      cases h
      simp only [wrap,d,Edit.apply,Program.succ,tail]
      rfl
    | step j x y w =>
      let v : M.Config := ⟨j,x.apply u.left,y.apply u.right⟩
      rw [d] at h
      cases w with
      | none =>
        change M.emit t v = some cs at h
        simpa only [wrap,d] using ih (k := n+2) p h (by omega)
      | some c =>
        change (M.emit t v).map (c :: ·) = some cs at h
        cases f : M.emit t v with
        | none => rw [f] at h; contradiction
        | some rest =>
          rw [f] at h
          cases h
          have z := ih (k := n+1) (some c) f (by omega)
          simp only [wrap,d,tail]
          rw [Program.succ]
          change ((Program.run (F.wrap M) (n+1) (.tick j (some c)) v.left v.right).map
            (F.site (some c) :: ·)).map (F.gap p (some c) :: ·) = _
          rw [z]; rfl

def generator (g : Generator q) : Generator r :=
  ⟨(F.wrap g.machine).machine,2*g.c+3,g.d⟩

theorem emit {g : Generator q} {x : List Bool} {cs : List (Column q)}
    (h : g.machine.emit (g.fuel x) (g.machine.start x) = some cs) :
    (F.generator g).machine.emit ((F.generator g).fuel x) ((F.generator g).machine.start x) =
      some (F.output cs) := by
  have room : 2*g.fuel x + 2 ≤ (F.generator g).fuel x := by
    have pos : 0 < (x.length+1)^(g.d+1) := Nat.pow_pos (Nat.succ_pos x.length)
    simp only [Generator.fuel,generator,clock,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,
      Nat.mul_add]
    omega
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le room
  change (F.wrap g.machine).run ((F.generator g).fuel x) .start [] (x.map .inl) = _
  rw [e,show 2*g.fuel x + 2 + n = (2*g.fuel x + 1 + n) + 1 by omega,Program.succ]
  have z := F.simulate (k := 2*g.fuel x + 1 + n) none h (by omega)
  simp only [Machine.start] at z
  change ((F.wrap g.machine).run _ (.tick g.machine.initial none) [] (x.map .inl)).map
    (F.site none :: ·) = _
  rw [z]; rfl

#print axioms emit
end Frame
end Exchange.Rewriting
