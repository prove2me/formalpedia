-- Prove2me | Theorems.hex_fc.hex_6d.Thm_PIW_MinkowskiIdealBound_MinkR_algNorm_prod
-- name    : PIW.MinkowskiIdealBound.MinkR.algNorm_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:22:56.524118+00:00
-- url     : https://prove2.me/theorems/fc6d0340-5575-5302-b228-272a5c8a9e5a
-- title:
--   Mink R: alg Norm prod
-- statement:
--   The Mink R construction uses the alg Norm prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MinkowskiIdealBound/MinkReal.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MinkowskiIdealBound/MinkReal.lean#L13-L17

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_VecNormNonneg
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Module
open scoped Pointwise
noncomputable section
open PIW PIW.MinkowskiIdealBound PIW.MinkowskiIdealBound.MinkR
open scoped Classical

theorem PIW.MinkowskiIdealBound.MinkR.algNorm_prod {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    [Module.Free ℝ A] [Module.Finite ℝ A] [Module.Free ℝ B] [Module.Finite ℝ B] (x : A × B) :
    Algebra.norm ℝ x = Algebra.norm ℝ x.1 * Algebra.norm ℝ x.2 := by sorry
