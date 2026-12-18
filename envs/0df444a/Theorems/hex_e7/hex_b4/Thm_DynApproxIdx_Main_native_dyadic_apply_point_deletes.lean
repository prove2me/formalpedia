-- Prove2me | Theorems.hex_e7.hex_b4.Thm_DynApproxIdx_Main_native_dyadic_apply_point_deletes
-- name    : DynApproxIdx.Main.native_dyadic_apply_point_deletes
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T00:48:52.1127+00:00
-- url     : https://prove2.me/theorems/e7b45035-bfdb-5950-af51-0b13dcb96cf1
-- title:
--   Execute the physical range point deletions for one dyadic replay or direct step
-- statement:
--   Implement a fixed native fragment that either pops one queued record on a replay tick, deletes a currently live record directly after construction, or does no deletion if the replay queue is empty. Read the chosen record's physically stored point ordinal list, apply the concrete range-tree deletion kernel to those ordinals, and preserve other records' ordinal lists. The legal deletion log has a physical range-state checkpoint after each point deletion and its final range state contains exactly the surviving crossed points. Charge time in proportion to one plus the number of point ordinals times the per-point kernel charge.
-- source:
--   Charalampopoulos, Ellert, and Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, Sections 7.1–7.2 and Fact 8.3. These are proposed native refinements of the delayed dyadic schedule and deletion-only geometric backend. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_2a.hex_87.Def_DynApproxIdx_Main_NativeDyadicScheduler

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicScheduler
open DynApproxIdx.Main.DelayedDyadicCover (Block building replaying phaseSlots startRank phaseStart residentOrdinals cover)
open DynApproxIdx.Main.ErrataRebuild (Action Invariant target)
open DynApproxIdx.Main.PairedStaticRectangles (Point livePoints pointIDs pointOpLog)

theorem DynApproxIdx.Main.native_dyadic_apply_point_deletes :
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n head fuel virtualLimit addressBound : ℕ}
        (b : Block) (pts : List Point) (locations : List (ℕ × ℕ)) (state : ErrataRebuild.State)
        (a : Action) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 →
      RangeTree.RAM.eraseProgram.length + 1 < 2^w →
      (match a with
        | .insertionTick => replaying b n
        | .erase id => phaseStart b 2 ≤ n ∧ b.2 ∈ residentOrdinals n b.1 ∧ id ∈ state.reference
        | .idle => False) →
      Invariant state →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) →
      args s [slot b, (editCode a).1, (editCode a).2] →
      owner s b → queued s b head state.pending →
      payloadLog s b locations →
      rangeState s b pts (livePoints pts (state.physical : Set ℕ)) →
      EraseKernel w fuel virtualLimit pts →
      (∀ j ≥ virtualLimit, data s (slot b) j = 0) →
      addressFits w (slot b) addressBound → 8 < addressBound →
      head + state.pending.length < addressBound →
      (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
      (∀ id, target state a = some id → id < addressBound ∧ pointList s b pts id ∧
        ∀ j < (pointIDs pts id).length, Nat.pair id j < addressBound) →
      let count := (target state a).elim 0 (fun id => (pointIDs pts id).length)
      let state' := ErrataRebuild.step state a
      let head' := head + (state.pending.length - state'.pending.length)
      let ops := pointOpLog pts state [a]
      2 * (locations.length + count * fuel) + 1 < addressBound →
      FragmentRunWith P ω s (pc + frag.size) (slot b) (C * (1 + count * (fuel+1))) fun cost z =>
        owner z b ∧ queued z b head' state'.pending ∧
        RRValidFrom (livePoints pts (state.physical : Set ℕ)) ops ∧
        PointTrace P ω s b pts (livePoints pts (state.physical : Set ℕ)) ops cost ∧
        rangeState z b pts
          (ops.foldl (fun S op => op.apply S) (livePoints pts (state.physical : Set ℕ))) ∧
        rangeState z b pts (livePoints pts (state'.physical : Set ℕ)) ∧
        (∀ i, i ≠ 4 → i ≠ 5 → i ≠ 7 → z.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
        (∀ f i, 2 ≤ f → f ≤ 4 → z.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)) ∧
        ∃ locations', payloadLog z b locations' ∧ locations'.take locations.length = locations ∧
          locations'.length ≤ locations.length + count * fuel := by sorry
