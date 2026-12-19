-- Prove2me | Theorems.hex_e5.hex_ea.Thm_GlobalTheory_HilbertThetaSeries_LatBasis_exists_basis
-- name    : GlobalTheory.HilbertThetaSeries.LatBasis.exists_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:20:08.874384+00:00
-- url     : https://prove2.me/theorems/e5ead69e-1dda-5c50-be8b-6426ec9d3116
-- title:
--   Lat Basis: exists basis
-- statement:
--   The Lat Basis construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRealMatrixForLatticeAndDualWithDet.lean#L50-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRealMatrixForLatticeAndDualWithDet.lean#L50-L74

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_bd.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsRealMatrixForLatticeAndDualWithDet
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_f0.hex_c4.Thm_Formalism_IrreducibleCountingLemmas_TW_Idx_exists_basis
import Theorems.hex_d4.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_exists_basis
import Theorems.hex_8e.hex_2e.Thm_Formalism_L2_PairingIndexBounds_Rec_exists_basis
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_db.hex_60.Thm_Formalism_MainNotions_LatticeVariant_Pack_exists_basis
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_BoxSpan_exists_basis
import Theorems.hex_51.hex_f0.Thm_GlobalTheory_FamAlg_exists_basis
import Theorems.hex_55.hex_01.Thm_GlobalTheory_FockBasisMatrix_exists_basis
import Theorems.hex_af.hex_80.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis
import Theorems.hex_6b.hex_ea.Thm_GlobalTheory_IntegralCombination_exists_basis
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_LocalQuad_FiveVar_exists_basis
import Theorems.hex_a5.hex_2d.Thm_GlobalTheory_OddThetaNorm_exists_basis
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_OneBasis_Bridge_exists_basis
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_QuadNormBase_exists_basis
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_QuadraticZeta_exists_basis
import Theorems.hex_78.hex_ea.Thm_GlobalTheory_SecBasis_exists_basis
import Theorems.hex_58.hex_cc.Thm_GlobalTheory_SectionLimit_exists_basis
import Theorems.hex_f4.hex_b1.Thm_GlobalTheory_ShortVectors_exists_basis
import Theorems.hex_0b.hex_81.Thm_GlobalTheory_SplitLatBasis_exists_basis
import Theorems.hex_4c.hex_fe.Thm_GlobalTheory_TateSeq_exists_basis
import Theorems.hex_62.hex_ee.Thm_GlobalTheory_ThetaInter_exists_basis
import Theorems.hex_f2.hex_55.Thm_GlobalTheory_ThetaReal_UnivBasis_exists_basis
import Theorems.hex_a8.hex_fc.Thm_GlobalTheory_VVRank_exists_basis
import Theorems.hex_3e.hex_9c.Thm_GlobalTheory_ValuesTorsion_exists_basis
import Theorems.hex_b7.hex_1a.Thm_GlobalTheory_ZH_MinorBundle_exists_basis
import Theorems.hex_f2.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.LatBasis
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem GlobalTheory.HilbertThetaSeries.LatBasis.exists_basis [DecidableEq (InfinitePlace F)] : ∃ ω : Module.Basis (InfinitePlace F) ℚ F,
    (∀ x : F, IsIntegral ℤ x ↔ ∃ n : InfinitePlace F → ℤ, x = ∑ w, (n w : F) * ω w) ∧
    Algebra.discr ℚ ω = (discr F : ℚ) := by sorry
