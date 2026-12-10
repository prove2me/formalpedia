-- Prove2me | Theorems.hex_f1.hex_18.Thm_GlobalTheory_ClassRank_d_eq_of_classes
-- name    : GlobalTheory.ClassRank.d_eq_of_classes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T04:52:15.931496+00:00
-- url     : https://prove2.me/theorems/f118862a-4c83-5017-b151-91981ee4552e
-- title:
--   Class Rank: d eq of classes
-- statement:
--   The Class Rank construction uses the d eq of classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharZeroOfSetting.lean#L197-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharZeroOfSetting.lean#L197-L229

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_91.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRepsSurjective
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_3a.hex_fc.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsRec
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.L2.G.Model
noncomputable section
open GlobalTheory GlobalTheory.ClassRank
variable {p : ℕ}

theorem GlobalTheory.ClassRank.d_eq_of_classes (G : GAtP p) [IsFractionRing G.O G.Kf] [CharZero G.Kf] (htriv : G.TrivStab)
    {X : Type} [Fintype X] (cl : G.comp → G.P.Tup → X)
    (hiff : ∀ i i' L L', G.P.IsLatTup L → G.P.IsLatTup L' →
      (cl i L = cl i' L' ↔ i = i' ∧ ∃ γ : (G.lev i).Γ, L' = (G.lev i).smul γ L))
    (hsurj : ∀ x, ∃ i L, G.P.IsLatTup L ∧ cl i L = x) :
    G.d = Fintype.card X * ∏ x : (Σ v : Fin G.P.nV, Fin (G.P.n' v)),
      Nat.card (ssIdx (G.P.m + 1) (G.P.m + 1) (nuOf (G.P.lam0 x.1 x.2))) := by sorry
