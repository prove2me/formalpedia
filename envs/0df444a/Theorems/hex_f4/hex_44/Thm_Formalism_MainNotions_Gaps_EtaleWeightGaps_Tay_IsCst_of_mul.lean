-- Prove2me | Theorems.hex_f4.hex_44.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_IsCst_of_mul
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.IsCst.of_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:57:40.702861+00:00
-- url     : https://prove2.me/theorems/f444bf61-6d32-5285-8136-044f4aeaa8ab
-- title:
--   Is Cst: of mul
-- statement:
--   The Is Cst construction uses the of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L358-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L358-L362

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay
open MvPowerSeries Finset.HasAntidiagonal
variable {σ : Type*} {A : Type*} [CommRing A]
variable {τ : A →+* MvPowerSeries σ A}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.IsCst.of_mul {s y : A} (hs : IsCst τ s) (hsy : IsCst τ (s * y)) (hu : IsUnit s) : IsCst τ y := by sorry
