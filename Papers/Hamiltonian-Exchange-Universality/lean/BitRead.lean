import BitCases
import Packets

namespace Exchange.FixedCeiling.BitMachine
open Codec

variable {α β : Type} {a : Codec α} {b : Codec β} {f : α → Word} {g : β → Word}

def answer (f : α → Word) (r : Option (α × Word)) :=
  tag (fun p => pack (f p.1) p.2) r

/-- Includes failed parses. On success the unread suffix is returned,
not just its length, and no input is skipped or silently normalized. -/
structure Reader (a : Codec α) (f : α → Word) : Prop where
  exactRead : ∀ w x t, a.read w = some (x,t) → w = a.bits x ++ t
  time : Time (fun w => w) (fun w => answer f (a.read w))

namespace Reader

theorem inspect (h : Reader a f) {I : Type} {e w y : I → Word} (input : Time e w) (bad : Word)
    (fail : ∀ i, a.read (w i) = none → y i = bad)
    (good : ∀ {J : Type} (k : J → I) (x : J → α) (t : J → Word),
      (∀ j, a.read (w (k j)) = some (x j,t j)) → Time (fun j => e (k j)) (fun j => f (x j)) →
      Time (fun j => e (k j)) t → Time (fun j => e (k j)) (fun j => y (k j))) :
    Time e y := by
  refine Time.option (A := fun _ => α × Word) (fun _ p => pack (f p.1) p.2)
    (fun i => a.read (w i)) (input.trans (h.time.pull w)) ?_ ?_
  · intro J k m
    exact (Time.const _ bad).eq (fun j => (fail _ (m j)).symm)
  · intro J k p m out
    exact good k (fun j => (p j).1) (fun j => (p j).2) m out.fst out.snd

theorem recode {k : α → Word} (h : Reader a f) (p : Time f k) : Reader a k := by
  refine ⟨h.exactRead,h.inspect (.id _) [] (fun i m => by rw [m]; rfl) ?_⟩
  intro J u x t m cx ct
  exact (((cx.trans (p.pull x)).pair ct).cons true).eq (fun j => by rw [m]; rfl)

theorem via (h : Reader a f) (u : β → α) (v : α → β) (inv : ∀ x, v (u x) = x)
    (other : ∀ y, u (v y) = y) :
    Reader (a.via u v inv) (fun x => f (u x)) := by
  constructor
  · intro w x t r
    cases e : a.read w with
    | none => simp [Codec.via,e] at r
    | some p =>
      obtain ⟨z,d⟩ := p
      simp [Codec.via,e] at r
      obtain ⟨rfl,rfl⟩ := r
      simpa [Codec.via,other] using h.exactRead _ _ _ e
  · apply h.time.eq
    intro w
    cases e : a.read w with
    | none => simp [Codec.via,e,answer,tag]
    | some p => cases p; simp [Codec.via,e,answer,tag,other]

theorem pair (ha : Reader a f) (hb : Reader b g) :
    Reader (a.pair b) (fun z => pack (f z.1) (g z.2)) := by
  constructor
  · intro w z t r
    cases e : a.read w with
    | none => simp [Codec.pair,e] at r
    | some p =>
      obtain ⟨x,s⟩ := p
      cases d : b.read s with
      | none => simp [Codec.pair,e,d] at r
      | some p =>
        obtain ⟨y,u⟩ := p
        simp [Codec.pair,e,d] at r
        obtain ⟨rfl,rfl⟩ := r
        change w = (a.bits x ++ b.bits y) ++ u
        rw [ha.exactRead _ _ _ e,hb.exactRead _ _ _ d,List.append_assoc]
  · refine ha.inspect (.id _) [] (fun i m => by simp [Codec.pair,m,answer,tag]) ?_
    intro J k x s m cx cs
    refine hb.inspect cs [] (fun j h => by simp [Codec.pair,m,h,answer,tag]) ?_
    intro K l y t r cy ct
    exact ((((cx.pull l).pair cy).pair ct).cons true).eq
      (fun j => by simp [Codec.pair,m,r,answer,tag])

theorem cat (ha : Reader a a.bits) (hb : Reader b b.bits) :
    Reader (a.pair b) (a.pair b).bits := by
  apply (ha.pair hb).recode
  have h := Time.id (fun p : α × β => pack (a.bits p.1) (b.bits p.2))
  exact h.fst.cat h.snd

theorem alt (ha : Reader a a.bits) (hb : Reader b b.bits) :
    Reader (a.alt b) (a.alt b).bits := by
  constructor
  · intro w z t r
    rcases w with _|⟨(_|_),w⟩
    · contradiction
    · cases e : a.read w with
      | none => simp [Codec.alt,e] at r
      | some p =>
        obtain ⟨x,u⟩ := p
        simp [Codec.alt,e] at r
        obtain ⟨rfl,rfl⟩ := r
        exact congrArg (false :: ·) (ha.exactRead _ _ _ e)
    · cases e : b.read w with
      | none => simp [Codec.alt,e] at r
      | some p =>
        obtain ⟨x,u⟩ := p
        simp [Codec.alt,e] at r
        obtain ⟨rfl,rfl⟩ := r
        exact congrArg (true :: ·) (hb.exactRead _ _ _ e)
  · refine (Time.id _).word ?_ ?_
    · intro J k m
      exact (Time.const _ []).eq (fun j => by rw [m]; rfl)
    · intro bit J k w m cw
      cases bit
      · refine ha.inspect cw [] (fun i e => by simp [Codec.alt,m,e,answer,tag]) ?_
        intro K l x t r cx ct
        exact (((cx.cons false).pair ct).cons true).eq
          (fun j => by simp [Codec.alt,m,r,answer,tag])
      · refine hb.inspect cw [] (fun i e => by simp [Codec.alt,m,e,answer,tag]) ?_
        intro K l x t r cx ct
        exact (((cx.cons true).pair ct).cons true).eq
          (fun j => by simp [Codec.alt,m,r,answer,tag])

theorem bit : Reader Codec.bit Codec.bit.bits := by
  constructor
  · rintro (_|⟨b,w⟩) x t r
    · contradiction
    · simp [Codec.bit] at r; obtain ⟨rfl,rfl⟩ := r; rfl
  · refine (Time.id _).word ?_ ?_
    · intro J k h
      exact (Time.const _ []).eq (fun j => by rw [h]; rfl)
    · intro b J k w h cw
      exact (((Time.const _ [b]).pair cw).cons true).eq (fun j => by rw [h]; rfl)

private def seeking (r : Word × Word) := true::pack r.1 r.2
private def numStep (r : Word × Word) : Word :=
  match r.1 with
  | [] => [false]
  | false::bs => false::true::pack (r.2++[false]) bs
  | true::bs => seeking (bs,true::r.2)

private theorem num_time : Time seeking numStep := by
  have h : Time seeking (fun p => pack p.1 p.2) := (Time.id _).tail
  refine h.fst.word ?_ ?_
  · intro J k m
    exact (Time.const _ [false]).eq (fun j => by simp [numStep,m])
  · intro b J k w m cw
    have acc := h.snd.pull k
    cases b
    · exact ((((acc.cat (.const _ [false])).pair cw).cons true).cons false).eq
        (fun j => by simp [numStep,m])
    · exact ((cw.pair (acc.cons true)).cons true).eq (fun j => by simp [numStep,m,seeking])

private theorem unary_prefix (w : Word) (x : Nat) (t : Word) (r : number w = some (x,t)) :
    w = unary.bits x ++ t := by
  induction w generalizing x with
  | nil => contradiction
  | cons b w ih =>
    cases b
    · simp [number] at r; obtain ⟨rfl,rfl⟩ := r; rfl
    · cases e : number w with
      | none => simp [number,e] at r
      | some p =>
        obtain ⟨n,s⟩ := p
        simp [number,e] at r
        obtain ⟨rfl,rfl⟩ := r
        simpa [Codec.unary,List.replicate_succ] using congrArg (true :: ·) (ih n e)

private theorem num_trace (n k : Nat) (w : Word) (h : w.length + k ≤ n) :
    ∃ t, t ≤ w.length+1 ∧ Passes seeking numStep (2*n+2)
      (seeking (w,List.replicate k true))
      (false::answer (fun j => unary.bits (k+j)) (number w)) t := by
  induction w generalizing k with
  | nil =>
    exact ⟨1,by decide,.cons ([],List.replicate k true) rfl
      (by simp [seeking]; omega) .nil⟩
  | cons b w ih =>
    rw [List.length_cons] at h ⊢
    have size : (seeking (b::w,List.replicate k true)).length ≤ 2*n+2 := by
      simp [seeking]; omega
    cases b
    · exact ⟨1,by omega,.cons (false::w,List.replicate k true) rfl size .nil⟩
    · obtain ⟨t,m,r⟩ := ih (k+1) (by omega)
      refine ⟨t+1,by omega,.cons (true::w,List.replicate k true) rfl size ?_⟩
      rw [List.replicate_succ] at r
      cases e : number w with
      | none => simp only [number,e,Option.map_none] at r ⊢; exact r
      | some p =>
        obtain ⟨j,s⟩ := p
        simp only [number,e,Option.map_some,answer,tag,Nat.add_assoc,Nat.add_comm 1 j] at r ⊢
        exact r

theorem unary : Reader Codec.unary Codec.unary.bits := by
  refine ⟨unary_prefix,?_⟩
  let start := fun w => seeking (w,[])
  have initial : Time (fun w => w) start := ((Time.id _).pair (.const _ [])).cons true
  have n := Small.input (fun w => w)
  have done : Time (fun w => w)
      (fun w => false::answer (fun j => Codec.unary.bits (0+j)) (number w)) :=
    initial.iterate num_time (((Small.const _ 2).mul n).add (.const _ 2)) (n.add (.const _ 1))
      (fun w => num_trace w.length 0 w (Nat.le_refl _)) (fun _ => rfl)
  simpa using done.tail

#print axioms pair
#print axioms alt
#print axioms unary
end Reader
end Exchange.FixedCeiling.BitMachine
