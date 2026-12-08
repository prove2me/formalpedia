-- Prove2me | Theorems.hex_e2.hex_d7.Thm_MindUpload_ScanBridging_optimalGapBridgesUnderPassCap
-- name    : MindUpload.ScanBridging.optimalGapBridgesUnderPassCap
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T10:35:23.188787+00:00
-- url     : https://prove2.me/theorems/e2d70147-0793-5019-978d-510265461f99
-- title:
--   An exact optimality certificate for bundling repeat imaging passes
-- statement:
--   After detecting gaps in a serial image stack, a recovery job must completely re-image each of $n+1$ designated suspect blocks on a line. Without bundling, it would use one contiguous pass per block. It can bridge any gap between consecutive suspect blocks to combine their passes. Every gap $i$ has a strictly positive integer imaging cost $g_i$, possibly different across gaps. Baseline block costs are mandatory and do not change, each bridged gap is paid for once, there is no upper limit on individual pass length, and no other setup costs or constraints apply.
--
--   Suppose the pass cap requires at least $k$ of the $n$ gaps to be bridged, so a chosen set $S$ is feasible exactly when $|S|\ge k$. Its additional cost is $\sum_{i\in S}g_i$. Prove that a proposed feasible set $S$ minimizes that cost over all feasible sets if and only if
--   $$|S|=k \quad\text{and}\quad g_i\le g_j\quad\text{for every }i\in S,\ j\notin S.$$
--   This characterizes all optimum schedules, including ties, and gives a way to audit a schedule without comparing it to all feasible schedules. For example, four successive gaps with costs $9,2,7,2$ require bridging two gaps if five separate passes must be reduced to three. The two gaps of cost $2$ are sufficient, even though they are not consecutive. The model only concerns deterministic re-imaging costs on an ordered stack. It does not claim that damaged sections can be recovered, or that contiguous passes will have equal alignment quality.
-- source:
--   https://mind-upload.com/future.html

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

open scoped BigOperators

namespace MindUpload.ScanBridging

theorem optimalGapBridgesUnderPassCap {n : ℕ} (gapCost : Fin n → ℕ)
    (hpos : ∀ i, 0 < gapCost i) (k : ℕ) (s : Finset (Fin n)) (hs : k ≤ s.card) :
    (∀ t : Finset (Fin n), k ≤ t.card →
      (∑ i ∈ s, gapCost i) ≤ (∑ i ∈ t, gapCost i)) ↔
    s.card = k ∧ ∀ i ∈ s, ∀ j ∉ s, gapCost i ≤ gapCost j := by sorry

end MindUpload.ScanBridging
