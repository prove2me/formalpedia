-- Prove2me | Theorems.hex_ed.hex_eb.Thm_GlobalTheory_IndexIdeal_IsFrame_exists_basis
-- name    : GlobalTheory.IndexIdeal.IsFrame.exists_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:19:57.644666+00:00
-- url     : https://prove2.me/theorems/edeb63a2-3245-5cb9-aa55-172d94924c22
-- title:
--   Is Frame: exists basis
-- statement:
--   The Is Frame construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L290-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L290-L294

import Mathlib
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Definitions.hex_b5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociatesStatement
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecompositionStatement
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_BoxSpan_exists_basis
import Theorems.hex_51.hex_f0.Thm_GlobalTheory_FamAlg_exists_basis
import Theorems.hex_53.hex_03.Thm_GlobalTheory_FormalChartOf_exists_basis
import Theorems.hex_af.hex_80.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis
import Theorems.hex_6b.hex_ea.Thm_GlobalTheory_IntegralCombination_exists_basis
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_LocalQuad_FiveVar_exists_basis
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_OneBasis_Bridge_exists_basis
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_QuadraticZeta_exists_basis
import Theorems.hex_78.hex_ea.Thm_GlobalTheory_SecBasis_exists_basis
import Theorems.hex_58.hex_cc.Thm_GlobalTheory_SectionLimit_exists_basis
import Theorems.hex_4c.hex_fe.Thm_GlobalTheory_TateSeq_exists_basis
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
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.IndexIdeal
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.FlatCM GlobalTheory.PointMap GlobalTheory.GramAt
attribute [local instance] Over.cartesianMonoidalCategory
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]
  {Λ : Type} [CommRing Λ] [StarRing Λ] [Algebra ℤ_[ℓ] C] [Algebra ℤ_[ℓ] O] [IsScalarTower ℤ_[ℓ] O C]
  {J : Type} [DecidableEq J] {σ : J → Λ →+* O} (hs : IsSplitting (embC C σ)) (k : J)

theorem GlobalTheory.IndexIdeal.IsFrame.exists_basis {P : Point ℓ v O Λ} {n : ℕ} {f : (Fin n → ℤ_[ℓ] ⊗[ℤ] Λ) ≃ₗ[ℤ_[ℓ]] P.T}
    (hf : IsFrame P f) :
    ∃ w : Fin n → P.V, LinearIndependent C w ∧ Submodule.span O (Set.range w) = P.latTQuot hs k := by sorry
