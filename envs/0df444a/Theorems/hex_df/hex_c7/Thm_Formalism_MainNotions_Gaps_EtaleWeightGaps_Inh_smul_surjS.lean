-- Prove2me | Theorems.hex_df.hex_c7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_smul_surjS
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.smul_surjS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:46:05.561541+00:00
-- url     : https://prove2.me/theorems/dfc7402d-5bde-56fb-9b35-fd9f80dd36ab
-- title:
--   Inh: smul surj S
-- statement:
--   The Inh construction uses the smul surj S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L433-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L433-L439

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable (D : D7) (K : Type) [Field K] [NumberField K] (e : 𝓞 K ≃+* D.what₂.O)
  (Sg : ∀ j, WeightFamilies.Wt D j → Prop)
variable {D K Sg}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.smul_surjS {j : ℕ} (w : WeightFamilies.Wt D j) {s : 𝓞 K} (hs : s ≠ 0) :
    Function.Surjective (s • (LinearMap.id : (provS D K e Sg).Cusp j w →ₗ[𝓞 K] (provS D K e Sg).Cusp j w)) := by sorry
