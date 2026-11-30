-- Prove2me | Theorems.hex_f0.hex_af.Thm_GlobalTheory_PositiveDefiniteFormIdentities_form_pull
-- name    : GlobalTheory.PositiveDefiniteFormIdentities.form_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:10:53.9688+00:00
-- url     : https://prove2.me/theorems/f0af89f1-c7cc-5bc3-a736-c5273101579e
-- title:
--   Positive Definite Form Identities: form pull
-- statement:
--   The Positive Definite Form Identities construction uses the form pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeSignatureOnePreservesPosDefForm.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeSignatureOnePreservesPosDefForm.lean#L9-L11

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOne
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeSignatureOnePreservesPosDefForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical ComplexOrder
open GlobalTheory GlobalTheory.PositiveDefiniteFormIdentities

theorem GlobalTheory.PositiveDefiniteFormIdentities.form_pull {n : ℕ} (h Z : Matrix (Fin n) (Fin n) ℂ) (v v' : Fin n → ℂ) :
    star (Z *ᵥ v) ⬝ᵥ h *ᵥ (Z *ᵥ v') = star v ⬝ᵥ (Zᴴ * h * Z) *ᵥ v' := by sorry
