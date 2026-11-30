-- Prove2me | Theorems.hex_ec.hex_62.Thm_GlobalTheory_ScalarNewton_det_pmat_add
-- name    : GlobalTheory.ScalarNewton.det_pmat_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:46:13.562256+00:00
-- url     : https://prove2.me/theorems/ec62fd09-4d80-5501-a1be-216b58d3aafe
-- title:
--   Scalar Newton: det pmat add
-- statement:
--   The Scalar Newton construction uses the det pmat add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L82-L89

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalarCapelliTruncatedPerelomovPopov
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Finset Polynomial
open GlobalTheory GlobalTheory.ScalarNewton
open Matrix
variable (m : ℕ) (χ : Fin (m + 1) → ℂ)

theorem GlobalTheory.ScalarNewton.det_pmat_add : (pmat m χ + Matrix.of fun _ _ => (1 : ℂ[X])).det =
    ∏ s, (X + C (χ s - (m : ℂ) / 2 + 1)) := by sorry
