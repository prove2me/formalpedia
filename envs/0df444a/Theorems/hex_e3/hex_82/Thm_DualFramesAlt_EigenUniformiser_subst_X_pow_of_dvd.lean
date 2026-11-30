-- Prove2me | Theorems.hex_e3.hex_82.Thm_DualFramesAlt_EigenUniformiser_subst_X_pow_of_dvd
-- name    : DualFramesAlt.EigenUniformiser.subst_X_pow_of_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:16.014865+00:00
-- url     : https://prove2.me/theorems/e382ba54-4347-4cad-9e31-241b950ebe32
-- title:
--   Eigen Uniformiser: subst X pow of dvd
-- statement:
--   The Eigen Uniformiser construction uses the subst X pow of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L139-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L139-L150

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

theorem DualFramesAlt.EigenUniformiser.subst_X_pow_of_dvd {s : ℕ} (hs : s ≠ 0) (g : PowerSeries O)
    (hg : ∀ k, coeff k g ≠ 0 → s ∣ k) :
    g = PowerSeries.subst (X ^ s : PowerSeries O) (mk fun m => coeff (m * s) g) := by sorry
