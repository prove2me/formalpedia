-- Prove2me | Theorems.hex_f2.hex_9a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTA_constantCoeff_alg
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LTA.constantCoeff_alg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:24:58.975938+00:00
-- url     : https://prove2.me/theorems/f29a81aa-683a-4908-a6d4-347d96994078
-- title:
--   LTA: constant Coeff alg
-- statement:
--   The LTA construction uses the constant Coeff alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsGLLatBasisOfIsSplitEquiv.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsGLLatBasisOfIsSplitEquiv.lean#L19-L27

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTA
open PowerSeries
variable {O : Type*} [CommRing O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LTA.constantCoeff_alg (h : O⟦X⟧ →ₐ[O] O⟦X⟧) (hX : constantCoeff (h X) = 0) (k : O⟦X⟧) :
    constantCoeff (h k) = constantCoeff k := by sorry
