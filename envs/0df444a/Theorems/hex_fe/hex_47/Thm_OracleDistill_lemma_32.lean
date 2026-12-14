-- Prove2me | Theorems.hex_fe.hex_47.Thm_OracleDistill_lemma_32
-- name    : OracleDistill.lemma_32
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:10.745923+00:00
-- url     : https://prove2.me/theorems/fe47e964-017f-55dd-8790-657fe445abc7
-- title:
--   Lemma 32 — H(α) − α − H(2α)/2 > α²/2
-- statement:
--   (Entropy inequality; arXiv:2609.31596v1, Lemma 32, p. 74). For all `α ∈ (0, 1/2)`, `H(α) − α − (1/2)H(2α) > α²/2` (E25).
--
--   Differences from the source: none.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 32, p. 74

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 32** (Entropy inequality; arXiv:2609.31596v1, Lemma 32, p. 74). For all `α ∈ (0, 1/2)`,
`H(α) − α − (1/2)H(2α) > α²/2` (E25). -/
theorem lemma_32 (α : ℝ) (h0 : 0 < α) (h1 : α < 1 / 2) :
    α ^ 2 / 2 < H2 α - α - H2 (2 * α) / 2 := by sorry

end OracleDistill
