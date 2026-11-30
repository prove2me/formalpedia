-- Prove2me | Theorems.hex_ec.hex_be.Thm_UpperTheory_Esk_OrbitalSingularIntegrals_osgFin
-- name    : UpperTheory.Esk.OrbitalSingularIntegrals.osgFin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:59.547462+00:00
-- url     : https://prove2.me/theorems/ecbe630b-593b-406b-8486-c626f75bf130
-- title:
--   Orbital Singular Integrals: osg Fin
-- statement:
--   The Orbital Singular Integrals construction uses the osg Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ContinuousCompTorusMap.lean#L125-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ContinuousCompTorusMap.lean#L125-L139

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_27.hex_f5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ContinuousCompTorusMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Esk UpperTheory.Esk.OrbitalSingularIntegrals
open Complex Metric MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.Osgood
open scoped Real
variable {n : ℕ}

theorem UpperTheory.Esk.OrbitalSingularIntegrals.osgFin (U : Set (Fin n → ℂ)) (hU : IsOpen U) (f : (Fin n → ℂ) → ℂ) (hf : SepHol f U) :
    AnalyticOnNhd ℂ f U := by sorry
