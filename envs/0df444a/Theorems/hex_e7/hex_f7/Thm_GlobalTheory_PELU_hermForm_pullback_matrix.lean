-- Prove2me | Theorems.hex_e7.hex_f7.Thm_GlobalTheory_PELU_hermForm_pullback_matrix
-- name    : GlobalTheory.PELU.hermForm_pullback_matrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:46:52.235854+00:00
-- url     : https://prove2.me/theorems/e7f76dfb-f193-5df7-8cf5-85aceff0da54
-- title:
--   PELU: herm Form pullback matrix
-- statement:
--   The PELU construction uses the herm Form pullback matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompLinearEquivIntertwining.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompLinearEquivIntertwining.lean#L9-L15

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompLinearEquivIntertwining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PELU
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix

theorem GlobalTheory.PELU.hermForm_pullback_matrix {g : ℕ} (Hm B : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℂ) :
    hermForm (Bᵀ * Hm * B.map star) u v = hermForm Hm (B *ᵥ u) (B *ᵥ v) := by sorry
