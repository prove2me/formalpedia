-- Prove2me | Theorems.hex_dc.hex_d0.Thm_DualFramesAlt_EigenUniformiser_algHom_subst
-- name    : DualFramesAlt.EigenUniformiser.algHom_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:08:00.008192+00:00
-- url     : https://prove2.me/theorems/dcd07c4a-d0ac-4b76-9ba8-2489eb7eef8e
-- title:
--   Eigen Uniformiser: alg Hom subst
-- statement:
--   The Eigen Uniformiser construction uses the alg Hom subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L45-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L45-L63

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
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
variable {O : Type*} [CommRing O]

theorem DualFramesAlt.EigenUniformiser.algHom_subst (φ : PowerSeries O →ₐ[O] PowerSeries O)
    (hφ : constantCoeff (φ X) = 0) {p : PowerSeries O} (hp : constantCoeff p = 0)
    (g : PowerSeries O) :
    φ (PowerSeries.subst p g) = PowerSeries.subst (φ p) g := by sorry
