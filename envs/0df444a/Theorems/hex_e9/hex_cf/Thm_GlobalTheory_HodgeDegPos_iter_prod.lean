-- Prove2me | Theorems.hex_e9.hex_cf.Thm_GlobalTheory_HodgeDegPos_iter_prod
-- name    : GlobalTheory.HodgeDegPos.iter_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:32.677811+00:00
-- url     : https://prove2.me/theorems/e9cf6c2a-b3d5-402b-ad87-0916c2fb0d6c
-- title:
--   Hodge Deg Pos: iter prod
-- statement:
--   The Hodge Deg Pos construction uses the iter prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L101-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L101-L114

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

theorem GlobalTheory.HodgeDegPos.iter_prod {κ : Type} (T : Finset κ) (l : κ → A) (W : A) (c : ℝ) (hW : D W = 0)
    (hl : ∀ p ∈ T, D (l p) = algebraMap ℝ A c) :
    D^[T.card] ((∏ p ∈ T, l p) * W) = ((T.card.factorial : ℝ) * c ^ T.card) • W := by sorry
