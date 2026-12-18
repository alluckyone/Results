import BitEdges

namespace Exchange.FixedCeiling.BitMachine
open WordCNF
open scoped Splice
variable {q k : Nat} {I : Type} {n : I → Nat} {e : I → BitMachine.Word}
  {A : ∀ i, Host (n i) q k} {s : ∀ i, Vector (Fin q) (n i+1)}
  {H : Digraph q}

local instance pairEq {ι : Type} [DecidableEq ι] {d : Nat} (B : Splice ι k d) :
    DecidableEq B.Pair := inferInstanceAs (DecidableEq (B.Node × B.Node))

local instance oldEq {ι : Type} [DecidableEq ι] (G : Network ι) (k : Nat) :
    DecidableEq (G.Pair k) := inferInstanceAs (DecidableEq (G.Node k × G.Node k))

namespace Time
variable (cut : Time e (fun i => outerBits (A i) (A i).cut))
include cut

private theorem link (j : Fin (k-1+1)) :
    Time e (fun i => pairBits (A i) ((A i).link j)) := by
  have a : Time e (fun i => node (A i) ((A i).link j).1) := by
    cases j using Fin.cases with
    | zero => exact cut.fst.eq (fun i => by rw [Splice.start]; rfl)
    | succ j =>
      exact (Time.const _ (vertex (.pad j.val 1))).eq (fun i => by rw [Splice.leave]; rfl)
  have b : Time e (fun i => node (A i) ((A i).link j).2) := by
    cases j using Fin.lastCases with
    | last => exact cut.snd.eq (fun i => by rw [Splice.finish]; rfl)
    | cast j =>
      exact (Time.const _ (vertex (.pad j.val 0))).eq (fun i => by rw [Splice.enter]; rfl)
  exact a.pair b

/-- Filter the designated connector, then write the links and cube
interiors. For zero pads the sole link has both old endpoints. -/
theorem splice {old : ∀ i, Work (List ((A i).net.Pair k))} (pads : Blocks.Edges)
    (edges : Time e (fun i => rows (outerBits (A i)) (old i).out)) :
    Time e (fun i => rows (pairBits (A i)) ((A i).extend (old i) pads).out) := by
  let J := (i : I) × (A i).net.Pair k
  let c := fun i => outerBits (A i)
  have same := Time.is (I := J) (c := fun r => c r.1) (x := fun r => r.2)
    (y := fun r => (A r.1).cut) (fun r => outer_inj (A r.1)) (Time.arg e c) (cut.lift c)
  have keep := edges.filter (fun i p => decide (p ≠ (A i).cut))
    (same.not.eq (fun _ => by simp))
  have links := fixedMap (Exchange.indices (k-1+1)) (fun i => pairBits (A i)) (fun i => (A i).link)
    (fun j => link cut j)
  have panels := fixedGather (Exchange.indices (k-1)) (fun i => pairBits (A i))
    (fun i j => pads.map ((A i).inner j)) (fun j => fixedMap pads _ _ (fun v =>
      Time.const e (edge (.pad j.val v.1,.pad j.val v.2))))
  apply (keep.cat (links.append panels)).eq
  intro i
  simp only [Splice.extend,Work.join,Work.paint,Work.keep,Work.gather_out,Work.emit,
    rows.append,rows.map,outerBits]
  rfl

end Time

namespace Ready
variable (h : Ready e (fun i => (A i).net)) (w : Time e (fun i => letters (s i)))
  (cut : Time e (fun i => outerBits (A i) (A i).cut))
include h w cut

theorem raw : Time e (fun i => rows (pairBits (A i)) (A i).rawHost.out) := by
  have ext := cut.splice Blocks.cube (h.edgeList (A := A) w none (Network.available k))
  simpa only [colours,Splice.rawHost] using ext

theorem mask (z : Selector.Switch) (dirty : Bool) :
    Time e (fun i => rows (pairBits (A i)) ((A i).maskList
      (encode (Words.initial (s i).get,z)) dirty).out) := by
  have old := h.edgeList (A := A) w (some z) (Network.track k)
  have ext := cut.splice (Splice.patch dirty) old
  have norm := ext.unique (fun i => pair_inj (A i))
  simpa only [colours,Splice.maskList,Work.normalize] using norm

theorem graph :
    Time e (fun i => table ((A i).graph.out.rename (label (A i)))) := by
  have raw := h.raw (A := A) w cut
  let c := fun i => pairBits (A i)
  have p := Time.arg e c
  have flat := Time.gather c (fun i => node (A i)) (fun i => (A i).rawHost.out)
    (fun _ a => [a.1,a.2]) raw (p.fst.pair (p.snd.pair (.const _ [])))
  have vs := flat.unique (fun i => node_inj (A i))
  have es := raw.unique (fun i => pair_inj (A i))
  apply (vs.pair es).eq
  intro i
  simp only [table,Table.rename,Splice.graph,Splice.endsOf,Work.normalize,Work.gather_out,
    Work.emit,rows.map]
  rfl

theorem instanceTime :
    Time e (fun i => instanceBits ((printTables (A i) (s i).get).out.rename (label (A i)))) := by
  have host := h.graph (A := A) w cut
  have stream := h.mask (A := A) w cut
  have masks := (stream Selector.off true).pair
    ((stream Selector.on true).pair (stream Selector.off false))
  apply (host.fst.pair (host.snd.pair masks)).eq
  intro i
  simp only [instanceBits,printTables,Instance.rename,rows.map]
  rfl
end Ready

private theorem render (h : Ready e (fun i => (A i).net)) (w : Time e (fun i => letters (s i)))
    (wire : ∀ i, (A i).wire = (A i).net.point ⟨0,0⟩ false false) :
    Time e (fun i => instanceBits ((printTables (A i) (s i).get).out.rename (label (A i)))) := by
  let p := fun i => ((⟨0,0⟩ : (A i).net.Pos),false)
  have first : Time e (fun i => visit (p i)) :=
    .const _ (pack (pack [] []) (truth false))
  have cut := (h.boxPin false first).connector (A := A) (Fin.last (k-1+1))
  exact h.instanceTime (A := A) w (cut.eq (fun i => by rw [Splice.cut,wire]))

/-- No abstract work ticks occur here. The constructor reads only the
two coded words; its output agrees byte-for-byte with the table writer. -/
theorem build (H : Digraph q) (hk : 1 ≤ k) :
    Time (sourceBits (H := H)) (fun z => instanceBits (z.reduce hk).out) := by
  let A := fun z : Source H => (setup hk H z.target.get z.last).val.out
  have input := Time.id (sourceBits (H := H))
  have ready : Ready sourceBits (fun z : Source H => (A z).net) := by
    refine ⟨(Time.repeated k H (s := fun z : Source H => z.target) input.snd).eq ?_,?_⟩
    · intro z
      exact congrArg matrixBits (setup hk H z.target.get z.last).property.1.symm
    · exact fun z => (setup hk H z.target.get z.last).property.2.2.1
  have result := render (A := A) (s := fun z => z.start) ready input.fst
    (fun z => (setup hk H z.target.get z.last).property.2.2.2)
  simpa only [Source.reduce,compileGraph,writeLabels,A] using result

theorem writer (H : Digraph q) (hk : 1 ≤ k) :
    Time (sourceBits (H := H)) (fun z => (z.binary hk).out) := by
  simp only [Source.binary]
  exact (build H hk).trans (Time.packet.pull (fun z : Source H => (z.reduce hk).out))

theorem writerMachine (H : Digraph q) (hk : 1 ≤ k) :
    ∃ p : Code, ∃ c d, ∀ z : Source H, ∃ t,
      t+1 ≤ clock c d (sourceBits z).length ∧
      p.machine.Trace (clock c d (sourceBits z).length)
        (p.machine.start (sourceBits z)) (p.output (z.binary hk).out) t ∧
      p.machine.step (p.output (z.binary hk).out) = .inl (data (bits (z.binary hk).out).head?) :=
  (writer H hk).machine

#print axioms Time.splice
#print axioms Ready.graph
#print axioms Ready.mask
#print axioms build
#print axioms writer
#print axioms writerMachine
end Exchange.FixedCeiling.BitMachine
