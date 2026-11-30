-- Prove2me | Theorems.hex_f7.hex_14.Thm_DualFramesAlt_EigenUniformiser_coeff_sum_X_pow_mul_subst
-- name    : DualFramesAlt.EigenUniformiser.coeff_sum_X_pow_mul_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:08:07.198242+00:00
-- url     : https://prove2.me/theorems/f714868e-de8f-4eb3-98fe-2d330ee66a8d
-- title:
--   Eigen Uniformiser: coeff sum X pow mul subst
-- statement:
--   The Eigen Uniformiser construction uses the coeff sum X pow mul subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L158-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L158-L180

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

theorem DualFramesAlt.EigenUniformiser.coeff_sum_X_pow_mul_subst {s : ℕ} (hs : s ≠ 0) (a : Fin s → PowerSeries O)
    (j : Fin s) (m : ℕ) :
    coeff (s * m + j) (∑ i : Fin s, X ^ (i : ℕ) * PowerSeries.subst (X ^ s : PowerSeries O) (a i)) =
      coeff m (a j) := by sorry
