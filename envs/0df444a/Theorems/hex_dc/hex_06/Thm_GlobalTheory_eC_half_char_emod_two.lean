-- Prove2me | Theorems.hex_dc.hex_06.Thm_GlobalTheory_eC_half_char_emod_two
-- name    : GlobalTheory.eC_half_char_emod_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:05:04.371369+00:00
-- url     : https://prove2.me/theorems/dc068f0f-bf6a-4a48-9220-a6633f9fe474
-- title:
--   Global Theory: e C half char emod two
-- statement:
--   The Global Theory construction uses the e C half char emod two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsEqMulCanonicalThetaOfSignMultiplier.lean#L17-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsEqMulCanonicalThetaOfSignMultiplier.lean#L17-L47

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open Complex Matrix ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CanTh
open scoped Real
variable {g : ℕ}

theorem GlobalTheory.eC_half_char_emod_two (p q n n' : Fin g → ℤ) :
    eC (ofRealVec (fun i => (p i : ℝ) / 2) ⬝ᵥ ofIntVec n' -
      ofRealVec (fun i => (q i : ℝ) / 2) ⬝ᵥ ofIntVec n) =
    eC (ofRealVec (fun i => ((p i % 2 : ℤ) : ℝ) / 2) ⬝ᵥ ofIntVec n' -
      ofRealVec (fun i => ((q i % 2 : ℤ) : ℝ) / 2) ⬝ᵥ ofIntVec n) := by sorry
