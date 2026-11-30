-- Prove2me | Theorems.hex_e3.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_natCast_mul_2cd1416ac79e
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_intFl_natCast_mul_2cd1416ac79e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:54:35.771221+00:00
-- url     : https://prove2.me/theorems/e3e37a17-c5e0-486f-a5b7-9f28d0069d90
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B int Fl nat Cast mul 2cd1416ac79e: P2 M Ground Theory Heights  Heights Theorem B int Fl nat Cast mul 2cd1416ac79e
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B int Fl nat Cast mul 2cd1416ac79e construction uses the P2 M Ground Theory Heights  Heights Theorem B int Fl nat Cast mul 2cd1416ac79e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShFormula.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShFormula.lean#L33-L35

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c5.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_AntisymmetrizeBlockVandermondeOf
import Definitions.hex_a6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShFormula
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_intFl_natCast_mul_2cd1416ac79e (d : IndexData) (n : ℕ) (G : XPoly d) :
    intFl d ((n : XPoly d) * G) = n * intFl d G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«intFl_natCast_mul» := P2M_GroundTheory_Heights__Heights_TheoremB_intFl_natCast_mul_2cd1416ac79e
