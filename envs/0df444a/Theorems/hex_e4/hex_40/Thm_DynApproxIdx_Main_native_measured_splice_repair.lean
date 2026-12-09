-- Prove2me | Theorems.hex_e4.hex_40.Thm_DynApproxIdx_Main_native_measured_splice_repair
-- name    : DynApproxIdx.Main.native_measured_splice_repair
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:22:36.61796+00:00
-- url     : https://prove2.me/theorems/e440522e-a415-5f19-a8da-4285a3fb0d8b
-- title:
--   A linked word RAM repairs the row and compression-endpoint caches of a persistent splice
-- statement:
--   For source depth h and W fresh words, the linked program rebuilds every reachable record needed by the new root and preserves all old source records. Its bounded command count is at most (2h+1)(11W+4)+48W+8. The result supports both ordinal/raw lookup and exact numeric compression-endpoint summaries on the same persistent tree.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_df.hex_2a.Def_DynApproxIdx_Main_NativeCompanionReplay

namespace DynApproxIdx.Main

open DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredCompanionSweep DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionSchedule DynApproxIdx.Main.NativeCompanionReplay DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_measured_splice_repair (mode : NativeNumericFormation.Pass) (B : ℕ) (g : Layout) (old : Finset ℕ) (t : SignatureArena.Bin) :
    (NativeCompanionReplay.program mode).room ∧
    (Valid g → B<g.R → SignatureArena.placed B g.R g.hi g.original.mem g.root t →
      g.reachable=nodes g.original.mem g.root t → permitted t → (∀dim,weight dim (weighted t)<g.R) →
      cache mode B g g.original.mem old → previous g.original.mem g.lo old g.root t → depth t ≤ g.depthLimit →
      ∀ (s : NatState),Image g s ∅ ⟨old,[]⟩ →
      (∃ k d,BEval g.R (NativeCompanionReplay.program mode) s k d ∧ k ≤ budget g ∧ d.input=s.input ∧ d.output=s.output ∧
        finished mode B g old t d.mem ∧ ∀i,¬allowed g i → ¬writes g i → d.mem i=s.mem i) ∧
      ∀ (σ w : ℕ),g.R=cap σ → 8*((NativeCompanionReplay.program mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((NativeCompanionReplay.program mode).emit.code pc) → Matches s (view c) →
        ∃ steps,steps ≤ ((NativeCompanionReplay.program mode).emit.size+2)*budget g ∧ let out:=run P ω c steps
          out.pc=pc+(NativeCompanionReplay.program mode).emit.size ∧ finished mode B g old t (fun j=>(out.mem j).toNat) ∧ out.input=c.input ∧ out.output=c.output ∧
          (∀ j,Outside 64 j → ¬allowed g j → ¬writes g j → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) := by sorry

end DynApproxIdx.Main
