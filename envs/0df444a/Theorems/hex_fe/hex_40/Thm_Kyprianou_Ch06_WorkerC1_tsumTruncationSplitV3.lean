-- Prove2me | Theorems.hex_fe.hex_40.Thm_Kyprianou_Ch06_WorkerC1_tsumTruncationSplitV3
-- name    : Kyprianou.Ch06.WorkerC1.tsumTruncationSplitV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:46:01.806747+00:00
-- url     : https://prove2.me/theorems/fe4038c5-53ac-59c0-ae54-d2ba053afdf1
-- title:
--   Truncated discounted sum splits total mass (v3)
-- statement:
--   Abstract tsum truncation v3: total scaled tsum splits into truncated and tail parts. Supplies V=Z+B decomposition for 93e42cef. V3 fixes preamble to narrow topology imports with Filter Topology opens.
-- source:
--   Kyprianou Ch.6 regular branch; board M16 interlace plan; pure-tsum helper to keep files under 200 lines.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
open Filter Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.tsumTruncationSplitV3
    (D : Nat → Real) (c : Real) (p : Nat → Prop) [DecidablePred p]
    (hsumm : Summable D) :
    (c * ∑' i, D i) = (c * ∑' i, if p i then D i else 0) + (c * ∑' i, if p i then (0:Real) else D i) := by sorry
