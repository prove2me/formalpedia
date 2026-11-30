-- Prove2me | Theorems.hex_ee.hex_46.Thm_GlobalTheory_ThetaRank_Model_all_hold
-- name    : GlobalTheory.ThetaRank.Model.all_hold
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:09:01.779873+00:00
-- url     : https://prove2.me/theorems/ee4689b7-ee81-519b-aa48-ec4ab9ce848c
-- title:
--   Model: all hold
-- statement:
--   The Model construction uses the all hold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L358-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L358-L362

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open GlobalTheory.ThetaRank.Model

theorem GlobalTheory.ThetaRank.Model.all_hold : cls.ClassSum lat LinearMap.id ∧ cls.SeriesLaw ∧ cls.LatticeLaw ∧ cx.OrthSum ⊤ ∧
    cx.PosScalar LinearMap.id ∧ cx.GoodProj ⊤ pr ∧ pr ≠ 0 ∧ pr ≠ LinearMap.id ∧ ∀ h, Nat.card (cls.Gam h) = 2 := by sorry
