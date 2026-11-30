-- Prove2me | Theorems.hex_fa.hex_78.Thm_DualFramesAlt_EigenUniformiser_subst_substInv_subst
-- name    : DualFramesAlt.EigenUniformiser.subst_substInv_subst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:38.644109+00:00
-- url     : https://prove2.me/theorems/fa78b616-c95f-457c-92b7-1db4545da0da
-- title:
--   Eigen Uniformiser: subst subst Inv subst
-- statement:
--   The Eigen Uniformiser construction uses the subst subst Inv subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L79-L86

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

theorem DualFramesAlt.EigenUniformiser.subst_substInv_subst (f : PowerSeries O) :
    PowerSeries.subst (substInvOfIsUnit p hp1) (PowerSeries.subst p f) = f := by sorry
