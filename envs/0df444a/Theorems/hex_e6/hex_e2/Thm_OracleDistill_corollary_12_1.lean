-- Prove2me | Theorems.hex_e6.hex_e2.Thm_OracleDistill_corollary_12_1
-- name    : OracleDistill.corollary_12_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:19.110931+00:00
-- url     : https://prove2.me/theorems/e6e2f70c-e7b9-53b2-86b3-98cb22b0e935
-- title:
--   Corollary 12.1 — threshold w*=1: aggregation error ≤ 2(1−η)^{L/2} ≤ 2e^{−ηL/2}
-- statement:
--   (Aggregation error without response errors; arXiv:2609.31596v1, Corollary 12.1, p. 40). Set the threshold to `w* = 1`. Then for all `x, y, f`, the aggregation error with `τ = 0` satisfies `ϵ_agg(x, y; f, 0) ≤ 2(1 − η)^{L/2} ≤ 2e^{−ηL/2}` (B40).
--
--   Differences from the source: none.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 12.1, p. 40

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Corollary 12.1** (Aggregation error without response errors; arXiv:2609.31596v1,
Corollary 12.1, p. 40). Set the threshold to `w* = 1`. Then for all `x, y, f`, the aggregation error
with `τ = 0` satisfies `ϵ_agg(x, y; f, 0) ≤ 2(1 − η)^{L/2} ≤ 2e^{−ηL/2}` (B40). -/
theorem corollary_12_1 {n m : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (L : ℕ)
    (f : Bits n → Bits m) (x : Bits n) (y : Bits m) :
    epsAgg Θs L 1 f x y 0 ≤ 2 * (1 - matchedPower Θs) ^ ((L : ℝ) / 2) ∧
      2 * (1 - matchedPower Θs) ^ ((L : ℝ) / 2) ≤ 2 * Real.exp (-(matchedPower Θs * L / 2)) := by sorry

end OracleDistill
