-- Prove2me | Theorems.hex_e1.hex_a7.Thm_DualFramesAlt_EigenUniformiser_rho_subst_uniformiser
-- name    : DualFramesAlt.EigenUniformiser.rho_subst_uniformiser
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:23.559939+00:00
-- url     : https://prove2.me/theorems/e1a72369-6a7f-44d8-a73e-7b66d92b8037
-- title:
--   Eigen Uniformiser: rho subst uniformiser
-- statement:
--   The Eigen Uniformiser construction uses the rho subst uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L97-L102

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

theorem DualFramesAlt.EigenUniformiser.rho_subst_uniformiser (δ : Δ) (g : PowerSeries O) :
    D.ρ δ (PowerSeries.subst (pi1 D hs) g) =
      PowerSeries.subst (pi1 D hs) (rescale (D.ω δ : O) g) := by sorry
