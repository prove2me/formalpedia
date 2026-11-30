-- Prove2me | Theorems.hex_ec.hex_17.Thm_GlobalTheory_HodgeDegPos_deriv_prod_zero
-- name    : GlobalTheory.HodgeDegPos.deriv_prod_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:36:29.332546+00:00
-- url     : https://prove2.me/theorems/ec1744bb-b3c5-4679-9b8d-79a8b7fa2d1b
-- title:
--   Hodge Deg Pos: deriv prod zero
-- statement:
--   The Hodge Deg Pos construction uses the deriv prod zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L116-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L116-L124

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {A : Type} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A)

theorem GlobalTheory.HodgeDegPos.deriv_prod_zero {κ : Type} (T : Finset κ) (l : κ → A) (hl : ∀ p ∈ T, D (l p) = 0) :
    D (∏ p ∈ T, l p) = 0 := by sorry
