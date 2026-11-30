-- Prove2me | Theorems.hex_fd.hex_47.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_lineClass_d60d1bead5a5
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_lineClass_d60d1bead5a5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:04.99347+00:00
-- url     : https://prove2.me/theorems/fd47d151-2dc3-4d08-a4c4-2e6514d6e768
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B pderiv line Class d60d1bead5a5: P2 M Ground Theory Heights  Heights Theorem B pderiv line Class d60d1bead5a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B pderiv line Class d60d1bead5a5 construction uses the P2 M Ground Theory Heights  Heights Theorem B pderiv line Class d60d1bead5a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotOfPower.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotOfPower.lean#L11-L15

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_38.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotOfPower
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_lineClass_d60d1bead5a5 (d : IndexData) (u : Idx d → ℚ) (p : Idx d) :
    pderiv p (lineClass d u) = C (-(u p)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«pderiv_lineClass» := P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_lineClass_d60d1bead5a5
