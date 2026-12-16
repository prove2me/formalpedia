-- Prove2me | Theorems.hex_f5.hex_bf.Thm_XYSort_RAM_Request_findPivots_run
-- name    : XYSort.RAM.Request.findPivots_run
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:58:31.086229+00:00
-- url     : https://prove2.me/theorems/f5bf2075-16c5-5303-87c4-e1e8bed058e1
-- title:
--   Recovering pivot rows while preserving the independent sample words
-- statement:
--   Start from a valid batched comparison system, its chosen heavy rows and the retained forest. Fix the selection of independent rows and a compatible report on the marked gaps. Assume the pivot seed is reliable for this row matrix and that the stated sample, dimension and word bounds hold. The recovery command returns the prescribed pivot list and marked gaps within
--
--   $$
--   T\le 1000100000\,n^2.
--   $$
--
--   It preserves memory below $14n^5$ and leaves the suffix of the independent random words available for sampling the blocks. This separates the randomness used to choose the pivots from the randomness used by the later solver.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 6–12, Sections 4.1–5.4. The statement records an intermediate step of the formal proof.

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
set_option maxHeartbeats 3000000 in
theorem findPivots_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    {v : Words U n (spare n)} (hf : 70≤U.factor) (hn : 2^1000≤n)
    (hq : matchingCount n≤n) (work : 25*ell n^4≤n) (hm : M≤sampleLength n)
    (hs : sourceLimit n≤2*n) (cube : (sourceLimit n)^3≤n^2)
    (sys : SystemInput U s v tag P Q T) (out : Batch.Out s B)
    (choice : Propose.Chosen B D) (ready : Propose.Ready s tag P Q D T)
    (main : ForestAt s tag P Q T D hp)
    {ξ : Fin M → Finset (Fin M)}
    (fixed : ∀ z, Aux.Prepared z B D T hp → Highlight.Report z tag P Q D ξ)
    (sel : Selection tag P Q D T hp J α) {len : 20*(sources D T).card≤40*n}
    (ok : Reliable (matrixRows tag P Q D T hp) J (goodRows tag P Q D T hp) len
      (pivotSeed U (by omega) (BlockDraw.prior U v))) :
    ∃ u ≤ 1000100000*n^2, ∃ z, Exec U X Y tape findPivots s u z ∧ Stable s z 104 ∧
      (∀ j, j<14*n^5 → z.mem j=s.mem j) ∧
      Recovered U z B D T hp (dates tag P Q D T hp ξ) J α ∧ BlockDraw.Seed (BlockDraw.suffix U v) z := by sorry
end XYSort.RAM.Request
