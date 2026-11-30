-- Prove2me | Theorems.hex_df.hex_ca.Thm_DualFramesAlt_EigenUniformiser_isUnit_coeff_one_eigen_uniformiser
-- name    : DualFramesAlt.EigenUniformiser.isUnit_coeff_one_eigen_uniformiser
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:19:47.215021+00:00
-- url     : https://prove2.me/theorems/dfcae1ec-d3e3-488e-a1d1-6fb2623a9382
-- title:
--   Eigen Uniformiser: is Unit coeff one eigen uniformiser
-- statement:
--   The Eigen Uniformiser construction uses the is Unit coeff one eigen uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L70-L71

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
variable (D : Data O Δ)
variable (hs : IsUnit (Fintype.card Δ : O))

theorem DualFramesAlt.EigenUniformiser.isUnit_coeff_one_eigen_uniformiser : IsUnit (coeff 1 (pi1 D hs)) := by sorry
