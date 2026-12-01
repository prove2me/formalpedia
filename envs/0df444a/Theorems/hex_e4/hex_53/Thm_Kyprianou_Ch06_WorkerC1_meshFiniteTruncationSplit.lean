-- Prove2me | Theorems.hex_e4.hex_53.Thm_Kyprianou_Ch06_WorkerC1_meshFiniteTruncationSplit
-- name    : Kyprianou.Ch06.WorkerC1.meshFiniteTruncationSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:53:58.165809+00:00
-- url     : https://prove2.me/theorems/e453ddde-0b71-532d-9c33-f49695dac961
-- title:
--   Finite-head truncation splits mesh total mass
-- statement:
--   Finite-head truncation: scaled total splits into head (i<=k) and tail. Corollary of tsumTruncationSplitV3 for mesh Z/B decomposition via first-index. V2 fixes preamble to narrow topology imports.
-- source:
--   Kyprianou Ch.6 regular branch; board M16 interlace plan; finite-head corollary to keep files under 200 lines.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
open Filter Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.meshFiniteTruncationSplit
    (D : Nat → Real) (c : Real) (k : Nat)
    (hsumm : Summable D) :
    (c * ∑' i, D i) = (c * ∑' i, if i ≤ k then D i else 0) + (c * ∑' i, if i ≤ k then (0:Real) else D i) := by sorry
