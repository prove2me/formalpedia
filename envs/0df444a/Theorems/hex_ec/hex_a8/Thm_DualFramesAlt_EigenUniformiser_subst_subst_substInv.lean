-- Prove2me | Theorems.hex_ec.hex_a8.Thm_DualFramesAlt_EigenUniformiser_subst_subst_substInv
-- name    : DualFramesAlt.EigenUniformiser.subst_subst_substInv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:27.219135+00:00
-- url     : https://prove2.me/theorems/eca87a61-8ba5-4264-a29c-cf03262305e5
-- title:
--   Eigen Uniformiser: subst subst subst Inv
-- statement:
--   The Eigen Uniformiser construction uses the subst subst subst Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L70-L77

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
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1

theorem DualFramesAlt.EigenUniformiser.subst_subst_substInv (f : PowerSeries O) :
    PowerSeries.subst p (PowerSeries.subst (substInvOfIsUnit p hp1) f) = f := by sorry
