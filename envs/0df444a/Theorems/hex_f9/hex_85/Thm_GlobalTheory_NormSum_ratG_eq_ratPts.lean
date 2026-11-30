-- Prove2me | Theorems.hex_f9.hex_85.Thm_GlobalTheory_NormSum_ratG_eq_ratPts
-- name    : GlobalTheory.NormSum.ratG_eq_ratPts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:03:45.943705+00:00
-- url     : https://prove2.me/theorems/f985be04-b04f-52f7-a8cd-9a7ab35eda75
-- title:
--   Norm Sum: rat G eq rat Pts
-- statement:
--   The Norm Sum construction uses the rat G eq rat Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormSumPairRankZeroOfCurveCoordNorm.lean#L36-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormSumPairRankZeroOfCurveCoordNorm.lean#L36-L58

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum

theorem GlobalTheory.NormSum.ratG_eq_ratPts (D : D7) (N : ℕ) :
    ratG D N = (Formalism.UG.ratPts (F := ℚ) (D.host.conj : D.host.E →ₐ[ℚ] D.host.E) (1 : Matrix (Fin N) (Fin N) D.host.E)
      (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)).subgroupOf (GA D N) := by sorry
