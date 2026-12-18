-- Prove2me | Theorems.hex_f0.hex_67.Thm_OracleDistill_lemma_29
-- name    : OracleDistill.lemma_29
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:30.483464+00:00
-- url     : https://prove2.me/theorems/f067cd39-7b55-52d3-96f7-496fe4e4e447
-- title:
--   Lemma 29 — truncated Gram matrix H invertible with ‖H⁻¹‖ ≤ 2
-- statement:
--   (Invertibility of `H`; arXiv:2609.31596v1, Lemma 29, p. 74). If `I(β) > 6α`, then for sufficiently large `n` the matrix `H` (Eq. (E17), `r = ⌊αn⌋`, window width `β`) is invertible with `‖H^{−1}‖_op ≤ 2`. (`α > 0` and `β ∈ (0, 1/2)` are constants.)
--
--   Differences from the source:
--   - encoding: H invertible with ‖H^{−1}‖_op ≤ 2 for sufficiently large n → ∃ n₀ ∀ n ≥ n₀, IsUnit det H ∧ opNormR H⁻¹ ≤ 2 (r = ⌊αn⌋; constants α > 0, β ∈ (0, 1/2)); reason: same statement
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 29, p. 74

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 29** (Invertibility of `H`; arXiv:2609.31596v1, Lemma 29, p. 74). If `I(β) > 6α`, then for
sufficiently large `n` the matrix `H` (Eq. (E17), `r = ⌊αn⌋`, window width `β`) is invertible with
`‖H^{−1}‖_op ≤ 2`. (`α > 0` and `β ∈ (0, 1/2)` are constants.) -/
theorem lemma_29 (α β : ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hI : 6 * α < Ibeta β) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsUnit (Hmat n (Nat.floor (α * n)) β).det ∧
      opNormR (Hmat n (Nat.floor (α * n)) β)⁻¹ ≤ 2 := by sorry

end OracleDistill
