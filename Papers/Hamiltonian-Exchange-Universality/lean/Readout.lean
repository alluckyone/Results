import Factors
import Peak

namespace Exchange.Network
open Options

variable {ι : Type} (G : Network ι)

theorem used (i : ι) : i ∈ CNF.vars G.formula := by
  let q : Box G.size := ⟨i,0⟩
  let o := (G.loc q).1
  have eq : signed G.sign q = G.lit o := by
    have h := G.literal (G.loc q).1 (G.loc q).2
    rwa [Prod.eta,G.place] at h
  exact List.mem_flatMap.mpr ⟨G.clause o.1,List.mem_map_of_mem (listed o.1),
    List.mem_map.mpr ⟨G.lit o,List.mem_map_of_mem (listed o.2),congrArg Prod.fst eq.symm⟩⟩

include G in
theorem finite : FiniteSites ι := ⟨CNF.vars G.formula,G.used⟩

theorem pins (n : Nat) : FiniteSites (Pin n) := by
  refine ⟨(indices (n+1)).map (fun j => Pin.box j false) ++
    (indices (n+1)).map (fun j => Pin.box j true) ++ (indices n).map Pin.joint,?_⟩
  rintro (⟨j,(_|_)⟩|j) <;> simp [listed]

theorem sockets : FiniteSites G.Socket := finite_sigma G.finite (fun _ => pins _)

namespace Factor
variable {G} {s : Nat} (F : G.Factor s)

private theorem count_one {α : Type} [DecidableEq α] (xs : List α) (d : xs.Nodup) (v : α)
    (m : v ∈ xs) : xs.count v = 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp d
    by_cases e : x = v
    · subst v; simp [List.count_cons,List.count_eq_zero_of_not_mem h]
    · simp [List.count_cons,e,ih n ((List.mem_cons.mp m).resolve_left (Ne.symm e))]

private theorem total {α : Type} (xs : List α) (a b c : α → Bool)
    (deg : ∀ u, (a u).toNat + (b u).toNat + (c u).toNat = 2) :
    xs.countP a + xs.countP b + xs.countP c = 2*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have e := deg x
    rw [List.countP_cons,List.countP_cons,List.countP_cons,List.length_cons]
    cases u : a x <;> cases v : b x <;> cases w : c x <;> simp [u,v,w] at e ⊢ <;> omega

/-- Each colour matching is a permutation. Summing the input and
output degree equations therefore counts the same selected options. -/
theorem balance (i : ι) (xs : List (Pin (G.size i))) (d : xs.Nodup) (all : ∀ u, u ∈ xs) :
    xs.countP (fun u => F.live (G.source ⟨i,u⟩)) = xs.countP (fun v => F.live ⟨i,v⟩) := by
  classical
  have change (c : Bool) :
      xs.countP (fun v => F.take i (G.inverseMate i c v) c) =
      xs.countP (fun u => F.take i u c) := by
    have perm : (xs.map (G.inverseMate i c)).Perm xs := by
      apply List.perm_iff_count.mpr
      intro v
      have nd := distinct_map (f := G.inverseMate i c)
        (fun a b e => by simpa using congrArg (mate (G.sign i) c) e) d
      have m : v ∈ xs.map (G.inverseMate i c) :=
        List.mem_map.mpr ⟨_,all (mate (G.sign i) c v),G.inverse_mate i c v⟩
      rw [count_one _ nd v m,count_one _ d v (all v)]
    have e := perm.countP_eq (fun u => F.take i u c)
    rw [List.countP_map] at e
    exact e
  have a := total xs (fun u => F.take i u false) (fun u => F.take i u true)
    (fun u => F.live (G.source ⟨i,u⟩)) (fun u => by simpa only [F.sync] using F.inputs i u)
  have b := total xs (fun v => F.take i (G.inverseMate i false v) false)
    (fun v => F.take i (G.inverseMate i true v) true) (fun v => F.live ⟨i,v⟩) (F.outputs i)
  rw [change,change] at b
  omega

def clear (i : ι) := ∀ v, F.live ⟨i,v⟩ = true

theorem receives {i : ι} (h : F.clear i) (u : Pin (G.size i)) :
    F.live (G.source ⟨i,u⟩) = true := by
  obtain ⟨xs,d,l⟩ := enumerate (pins (G.size i))
  have b := F.balance i xs d l
  rw [List.countP_eq_length.mpr (fun v _ => h v),List.countP_eq_length] at b
  exact b _ (l u)

def bit (i : ι) := F.take i (.box 0 false) true

noncomputable def read (i : ι) : Option Bool := by
  classical
  exact if F.clear i then some (F.bit i) else none

theorem known {i : ι} {b : Bool} : F.read i = some b ↔ F.clear i ∧ F.bit i = b := by
  classical
  unfold read; split <;> simp_all

private theorem chooses (a b c : Bool) (e : a.toNat + b.toNat + 1 = 2) :
    (b = c ↔ (if c then b else a) = true) := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem choice {i : ι} (h : F.clear i) (u : Pin (G.size i)) (c : Bool) :
    F.take i u c = (F.bit i == c) := by
  let colour : Options.Port (G.size i) → Bool :=
    Sum.elim (fun p => F.take i p true) (fun q => F.take i (G.inverseMate i true q) true)
  have take (p : Pin (G.size i)) (b) : colour (.inl p) = b ↔ F.take i p b = true := by
    have e := F.inputs i p
    rw [sync,F.receives h] at e
    cases b <;> exact chooses _ _ _ e
  have agree (b p) : colour (.inl p) = b ↔ colour (.inr (mate (G.sign i) b p)) = b := by
    rw [take]
    let q := mate (G.sign i) b p
    have e := F.outputs i q
    change _ + (F.live ⟨i,q⟩).toNat = 2 at e
    rw [h q] at e
    have a : colour (.inr q) = b ↔ F.take i (G.inverseMate i b q) b = true := by
      cases b <;> exact chooses _ _ _ e
    simpa only [q,inverse_mate] using a.symm
  obtain ⟨b,k⟩ := (consistent _ colour).mp agree
  have eq : colour (.inl u) = F.bit i := (k _).trans (k (.inl (.box 0 false))).symm
  exact Bool.eq_iff_iff.mpr (by rw [← take,eq,beq_iff_eq])

noncomputable def missing : List G.Socket :=
  (enumerate G.sockets).choose.filter fun w => !F.live w

theorem missing_nodup : F.missing.Nodup :=
  List.filter_sublist.nodup (enumerate G.sockets).choose_spec.1

theorem absent (w : G.Socket) : w ∈ F.missing ↔ F.live w = false := by
  simp [missing,(enumerate G.sockets).choose_spec.2]

theorem blank (i : ι) (h : F.read i = none) : i ∈ F.missing.map Sigma.fst := by
  apply Classical.byContradiction
  intro ne
  have a : F.clear i := by
    intro u
    apply Bool.not_eq_false _ |>.mp
    exact fun e => ne (List.mem_map.mpr ⟨⟨i,u⟩,(F.absent _).mpr e,rfl⟩)
  exact Option.noConfusion (h.symm.trans (F.known.mpr ⟨a,rfl⟩))

theorem decode (h : ∀ w, F.live w = true) :
    ∃ b, G.embed s (F.bit,b) = F := by
  have ok (v : G.Slot s) : Blocks.fits s (F.core v) true true := by
    simpa only [sync,h] using F.blocks v.1 v.2
  let b (v) := (Blocks.index (ok v)).choose
  refine ⟨b,Factor.ext ?_ ?_ ?_⟩
  · funext i p c; exact (F.choice (fun u => h ⟨i,u⟩) p c).symm
  · funext w j; exact ((F.sync w j).trans (h w)).symm
  · exact funext fun v => (Blocks.index (ok v)).choose_spec.symm

/-- A disagreement on a read variable separates off a nonempty
option difference. No changed connector can meet that variable. -/
theorem compatible (H : G.Factor s) (h : F.move H) : Compatible F.read H.read := by
  let zone : G.Node s → Option ι := Sum.elim (fun v => some v.1) (fun _ => none)
  refine isolated _ h zone ?_
  rintro i ⟨a,b,r,t,ne⟩
  obtain ⟨f,rfl⟩ := F.known.mp r
  obtain ⟨g,rfl⟩ := H.known.mp t
  constructor
  · let p : Pin (G.size i) := .box 0 false
    refine ⟨.inl (G.input ⟨i,p⟩),.inl (G.output ⟨i,mate (G.sign i) (F.bit i) p⟩),?_,rfl⟩
    simp [edge,selected,F.choice f,H.choice g,Ne.symm ne]
  rintro (u|⟨⟨w,j⟩,p⟩) (v|⟨⟨r,k⟩,q⟩) d
  · by_cases e : F.options u v
    · obtain ⟨a,b,c,rfl,rfl,_⟩ := e; rfl
    · have z : H.options u v := Classical.byContradiction fun y => d (iff_of_false e y)
      obtain ⟨a,b,c,rfl,rfl,_⟩ := z; rfl
  · simp only [edge,sync] at d
    by_cases e : u = G.output r
    · subst u
      rcases r with ⟨a,v⟩
      by_cases eq : a = i
      · subst a; simp [f v,g v] at d
      · simp [zone,output,eq]
    · simp [e] at d
  · simp only [edge,sync] at d
    by_cases e : v = G.input (G.wire w)
    · subst v
      generalize eq : G.wire w = r
      rcases r with ⟨a,u⟩
      by_cases same : a = i
      · subst a
        have src := congrArg G.source eq
        rw [source_wire] at src
        simp [src,F.receives f,H.receives g] at d
      · simp [zone,input,same]
    · simp [e] at d
  · rfl

#print axioms balance
#print axioms choice
#print axioms blank
#print axioms decode
#print axioms compatible
end Factor

theorem read_embed (s : Nat) (z : Active ι (G.Slot s)) :
    (G.embed s z).read = full z.1 := by
  funext i
  apply (G.embed s z).known.mpr
  exact ⟨fun _ => rfl,by simp [Factor.bit,embed]⟩

#print axioms read_embed
end Exchange.Network
