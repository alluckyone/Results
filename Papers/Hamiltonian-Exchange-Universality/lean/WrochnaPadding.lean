import WrochnaCount
import WrochnaStream

namespace Exchange.Rewriting.Counter
open FixedCeiling Machine

structure Device (q : Nat) where
  c : Nat
  d : Nat
  lead : List (Column q)
  data : Bool → Column q
  terminal : Column q
  fill : Column q

namespace Device
variable {q : Nat} (D : Device q)

inductive State (D : Device q) where
  | pre (j : Fin (D.lead.length+1))
  | scan
  | body (j : Fin (D.c+1))
  | test (i : Fin D.d)
  | undo (i : Fin D.d)
  | done
  deriving DecidableEq

instance : Book (State D) :=
  Book.image (α := Option (Option
    (Fin (D.lead.length+1) ⊕ Fin (D.c+1) ⊕ Bool × Fin D.d))) (fun
    | none => .done
    | some none => .scan
    | some (some (.inl j)) => .pre j
    | some (some (.inr (.inl j))) => .body j
    | some (some (.inr (.inr (false,i)))) => .test i
    | some (some (.inr (.inr (true,i)))) => .undo i) (by
      rintro (j|_|j|i|i|_)
      · exact ⟨some (some (.inl j)),rfl⟩
      · exact ⟨some none,rfl⟩
      · exact ⟨some (some (.inr (.inl j))),rfl⟩
      · exact ⟨some (some (.inr (.inr (false,i)))),rfl⟩
      · exact ⟨some (some (.inr (.inr (true,i)))),rfl⟩
      · exact ⟨none,rfl⟩)

def resume (h : Nat) : State D :=
  if e : h < D.d then .test ⟨h,e⟩ else .done

/-- The left stack is a unary counter after the scan. Every descent
moves one unit onto the right stack, tagged by the loop level. Undoing
a level restores exactly its units and leaves the outer loops intact. -/
def program : Program (State D) D.d q :=
  ⟨.pre 0,fun state l r =>
    match state with
    | .pre j =>
      if h : j.val < D.lead.length then
        .step (.pre ⟨j.val+1,by omega⟩) .stay .stay (some D.lead[j.val])
      else .step .scan .stay .stay none
    | .scan =>
      match r with
      | some (.inl b) => .step .scan (.push (.inl false)) .pop (some (D.data b))
      | none => .step (.body 0) .stay .stay (some D.terminal)
      | some (.inr _) => .stop
    | .body j =>
      if h : j.val < D.c then
        .step (.body ⟨j.val+1,by omega⟩) .stay .stay (some D.fill)
      else .step (D.resume 0) .stay .stay none
    | .test i =>
      match l with
      | none => .step (.undo i) .stay .stay none
      | some _ => .step (.body 0) .pop (.push (.inr i)) none
    | .undo i =>
      if r = some (.inr i) then .step (.undo i) (.push (.inl false)) .pop none
      else .step (D.resume (i.val+1)) .stay .stay none
    | .done => .stop⟩

private def Span (t : Nat) (i : State D) (l r : List (Symbol D.d))
    (j : State D) (a b : List (Symbol D.d)) (w : List (Column q)) :=
  ∀ fuel rest, D.program.run fuel j a b = some rest →
    D.program.run (t+fuel) i l r = some (w ++ rest)

variable {D}

private theorem Span.trans {i j k : State D} {t u l r a b x y w z}
    (h : D.Span t i l r j a b w) (g : D.Span u j a b k x y z) :
    D.Span (t+u) i l r k x y (w ++ z) := by
  intro f rest e
  rw [Nat.add_assoc,List.append_assoc]
  exact h _ _ (g _ _ e)

private theorem silent {i j : State D} {l r : List (Symbol D.d)} (x y : Edit (Symbol D.d))
    (h : D.program.code i l.head? r.head? = .step j x y none) :
    D.Span 1 i l r j (x.apply l) (y.apply r) [] := by
  intro f rest e; rw [Nat.one_add,Program.succ,h]; exact e

private theorem write {i j : State D} {l r : List (Symbol D.d)} {w : Column q}
    (x y : Edit (Symbol D.d)) (h : D.program.code i l.head? r.head? = .step j x y (some w)) :
    D.Span 1 i l r j (x.apply l) (y.apply r) [w] := by
  intro f rest e
  rw [Nat.one_add,Program.succ,h]
  change (D.program.run _ j _ _).map (w :: ·) = _
  rw [e]; rfl

variable (D)

private theorem prefix_run (n : Nat) (j : Fin (D.lead.length+1)) (eq : j.val+n = D.lead.length)
    (l r : List (Symbol D.d)) :
    D.Span (n+1) (.pre j) l r .scan l r (D.lead.drop j.val) := by
  induction n generalizing j with
  | zero =>
    have ge : ¬ j.val < D.lead.length := by omega
    rw [show j.val = D.lead.length by omega,List.drop_length]
    exact silent .stay .stay (by simp [program,ge])
  | succ n ih =>
    have lt : j.val < D.lead.length := by omega
    let k : Fin (D.lead.length+1) := ⟨j.val+1,by omega⟩
    have a : D.Span 1 (.pre j) l r (.pre k) l r [D.lead[j.val]] :=
      write .stay .stay (by simp [program,lt,k])
    rw [List.drop_eq_getElem_cons lt,Nat.add_comm (n+1) 1]
    exact a.trans (ih k (by unfold k; simp; omega))

private def pile {d : Nat} (n : Nat) : List (Symbol d) := List.replicate n (.inl false)

private theorem scan_run (x : List Bool) (n : Nat) :
    D.Span (x.length+1) .scan (pile n) (x.map .inl) (.body 0) (pile (n+x.length)) []
      (x.map D.data ++ [D.terminal]) := by
  induction x generalizing n with
  | nil => exact write .stay .stay rfl
  | cons b x ih =>
    have a : D.Span 1 .scan (pile n) ((b::x).map .inl)
        .scan (pile (n+1)) (x.map .inl) [D.data b] := by
      rw [pile,pile,List.replicate_succ]
      exact write (.push (.inl false)) .pop rfl
    rw [List.length_cons,Nat.add_comm (x.length+1) 1,
      show n+(x.length+1) = n+1+x.length by omega]
    exact a.trans (ih (n+1))

private theorem body_run (n : Nat) (j : Fin (D.c+1)) (eq : j.val+n = D.c)
    (l r : List (Symbol D.d)) :
    D.Span (n+1) (.body j) l r (D.resume 0) l r (List.replicate n D.fill) := by
  induction n generalizing j with
  | zero =>
    have ge : ¬ j.val < D.c := by omega
    exact silent .stay .stay (by simp [program,ge])
  | succ n ih =>
    have lt : j.val < D.c := by omega
    let k : Fin (D.c+1) := ⟨j.val+1,by omega⟩
    have a : D.Span 1 (.body j) l r (.body k) l r [D.fill] :=
      write .stay .stay (by simp [program,lt,k])
    rw [List.replicate_succ,Nat.add_comm (n+1) 1]
    exact a.trans (ih k (by unfold k; simp; omega))

private def Clean (h : Nat) (r : List (Symbol D.d)) :=
  ∀ i : Fin D.d, i.val < h → r.head? ≠ some (.inr i)

private theorem restore (i : Fin D.d) (n m : Nat) (r : List (Symbol D.d))
    (diff : r.head? ≠ some (.inr i)) :
    D.Span (n+1) (.undo i) (pile m) (List.replicate n (.inr i) ++ r)
      (D.resume (i.val+1)) (pile (n+m)) r [] := by
  induction n generalizing m with
  | zero =>
    rw [Nat.zero_add m,List.replicate_zero,List.nil_append]
    exact silent .stay .stay (by simp [program,diff])
  | succ n ih =>
    have a : D.Span 1 (.undo i) (pile m) (List.replicate (n+1) (.inr i) ++ r)
        (.undo i) (pile (m+1)) (List.replicate n (.inr i) ++ r) [] := by
      rw [pile,pile,List.replicate_succ,List.replicate_succ,List.cons_append]
      exact silent (.push (.inl false)) .pop (by simp [program])
    rw [Nat.add_comm (n+1) 1,show n+1+m = n+(m+1) by omega]
    exact a.trans (ih (m+1))

private theorem descend (i : Fin D.d)
    (inner : ∀ n r, D.Clean i.val r →
      D.Span (cost D.c i.val n) (.body 0) (pile n) r (.test i) (pile n) r
        (List.replicate (D.c * leaves i.val n) D.fill))
    (n : Nat) (r : List (Symbol D.d)) (clean : D.Clean i.val r) :
    D.Span (total (cost D.c i.val) n + (n+1)) (.body 0) (pile n) r
      (.undo i) [] (List.replicate n (.inr i) ++ r)
      (List.replicate (D.c * total (leaves i.val) n) D.fill) := by
  induction n generalizing r with
  | zero =>
    have a : D.Span 1 (.test i) [] r (.undo i) [] r [] := silent .stay .stay rfl
    simpa [pile,total] using (inner 0 r clean).trans a
  | succ n ih =>
    have a : D.Span 1 (.test i) (pile (n+1)) r
        (.body 0) (pile n) (.inr i::r) [] := by
      rw [pile,pile,List.replicate_succ]
      exact silent .pop (.push (.inr i)) rfl
    have next : D.Clean i.val (.inr i :: r) := by
      intro j lt; simp [show i ≠ j by omega]
    have path := ((inner (n+1) r clean).trans a).trans (ih _ next)
    rw [List.append_nil,List.replicate_append_replicate] at path
    rw [total,total,Nat.mul_add,List.replicate_succ' (a := Sum.inr i),List.append_assoc,
      List.singleton_append]
    rw [show cost D.c i.val (n+1) + total (cost D.c i.val) n + (n+1+1) =
      cost D.c i.val (n+1) + 1 + (total (cost D.c i.val) n + (n+1)) by omega]
    exact path

private theorem loops (h : Nat) (le : h ≤ D.d) (n : Nat) (r : List (Symbol D.d))
    (clean : D.Clean h r) :
    D.Span (cost D.c h n) (.body 0) (pile n) r (D.resume h) (pile n) r
      (List.replicate (D.c * leaves h n) D.fill) := by
  induction h generalizing n r with
  | zero =>
    simpa [cost,leaves] using D.body_run D.c 0 (by simp) (pile n) r
  | succ h ih =>
    let i : Fin D.d := ⟨h,le⟩
    have inner := ih (show h ≤ D.d by omega)
    have out : D.resume h = .test i := dif_pos le
    rw [out] at inner
    have a := D.descend i inner n r (fun j e => clean j (by unfold i at e; simp at e; omega))
    have b := D.restore i n 0 r (clean i (Nat.lt_succ_self h))
    simpa [cost,leaves,i] using a.trans b

theorem emit (x : List Bool) {f : Nat}
    (bound : (D.lead.length+1) + (x.length+1) + cost D.c D.d x.length + 1 ≤ f) :
    D.program.machine.emit f (D.program.machine.start x) =
      some (D.lead ++ x.map D.data ++ [D.terminal] ++
        List.replicate (D.c * leaves D.d x.length) D.fill) := by
  have l := D.prefix_run D.lead.length 0 (by simp) [] (x.map .inl)
  have s := D.scan_run x 0
  have t := D.loops D.d (Nat.le_refl _) x.length [] (by intro i _; simp)
  simp only [Fin.val_zero,List.drop_zero] at l
  rw [Nat.zero_add] at s
  rw [resume,dif_neg (Nat.lt_irrefl _)] at t
  have run := (l.trans s).trans t
  obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le bound
  rw [e,Nat.add_assoc _ 1 b]
  have endRun : D.program.run (1+b) .done (pile x.length) [] = some [] := by
    rw [Nat.one_add,Program.succ]; rfl
  change D.program.run _ (.pre 0) [] (x.map .inl) = _
  simpa [List.append_assoc] using run _ _ endRun

#print axioms emit
end Device

theorem generator {q : Nat} (lead : List (Column q)) (data : Bool → Column q)
    (terminal fill : Column q) (c d : Nat) :
    ∃ g : Generator q, ∀ x, g.machine.emit (g.fuel x) (g.machine.start x) =
      some (lead ++ x.map data ++ [terminal] ++ List.replicate (padding c d x.length) fill) := by
  let D : Device q := ⟨block c d,d+1,lead,data,terminal,fill⟩
  exact ⟨⟨D.program.machine,coefficient lead.length D.c d,d⟩,fun x =>
    D.emit x (budget lead.length D.c d x.length)⟩

#print axioms generator
end Exchange.Rewriting.Counter
