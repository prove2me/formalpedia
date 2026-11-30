-- Prove2me | Theorems.hex_e5.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_pow_81b30ccd5ab4
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_pow_81b30ccd5ab4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:54:40.916826+00:00
-- url     : https://prove2.me/theorems/e5b758c4-2a34-48f0-86a2-3b81cdc5b9fd
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B Sh Of Power pderiv line Class pow 81b30ccd5ab4: P2 M Ground Theory Heights  Heights Theorem B Sh Of Power pderiv line Class pow 81b30ccd5ab4
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B Sh Of Power pderiv line Class pow 81b30ccd5ab4 construction uses the P2 M Ground Theory Heights  Heights Theorem B Sh Of Power pderiv line Class pow 81b30ccd5ab4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShOfPower.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShOfPower.lean#L23-L28

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_1a.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShOfPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_pow_81b30ccd5ab4 (d : IndexData) (u : Idx d → ℚ) (p : Idx d) :
    pderiv p (lineClass d u ^ (d.D + 1)) =
      C (-((d.D + 1 : ℕ) : ℚ) * u p) * lineClass d u ^ d.D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«ShOfPower».«pderiv_lineClass_pow» := P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_pow_81b30ccd5ab4
