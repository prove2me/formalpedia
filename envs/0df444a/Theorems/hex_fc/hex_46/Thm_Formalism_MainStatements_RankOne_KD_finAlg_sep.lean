-- Prove2me | Theorems.hex_fc.hex_46.Thm_Formalism_MainStatements_RankOne_KD_finAlg_sep
-- name    : Formalism.MainStatements.RankOne.KD.finAlg_sep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T07:21:59.807839+00:00
-- url     : https://prove2.me/theorems/fc467d84-47ed-417f-a1ff-890fd3d73798
-- title:
--   KD: fin Alg sep
-- statement:
--   The KD construction uses the fin Alg sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/KDense.lean#L117-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/KDense.lean#L117-L132

import Definitions.hex_67.hex_a1.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_ParametricIntegralSmoothness_IntCommute
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne Formalism.MainStatements.RankOne.KD
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm
variable {n : ℕ} {K : Set (Mat n)} {hK : IsMatGroup K}

theorem Formalism.MainStatements.RankOne.KD.finAlg_sep : (finAlg (MG K hK)).SeparatesPoints := by sorry
