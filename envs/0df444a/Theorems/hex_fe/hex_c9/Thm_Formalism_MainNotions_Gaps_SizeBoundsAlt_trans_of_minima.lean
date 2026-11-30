-- Prove2me | Theorems.hex_fe.hex_c9.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_trans_of_minima
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.trans_of_minima
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:47:39.231327+00:00
-- url     : https://prove2.me/theorems/fec98bd2-0ad0-4586-8ee8-d7c5b8f7338b
-- title:
--   Size Bounds Alt: trans of minima
-- statement:
--   The Size Bounds Alt construction uses the trans of minima property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1295-L1300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1295-L1300

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.trans_of_minima (hT : PI.TransferenceMinima) {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]
    {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ}
    (M : Submodule (𝓞 K) V) (hM : Submodule.span K (M : Set V) = ⊤) (Hm : Herm N2 dH) (hc : Hm.Conj)
    (Ctr : ℝ) (hC : ((finrank K V * finrank ℚ K : ℕ) : ℝ) < Ctr) : Trans M Hm Ctr := by sorry
