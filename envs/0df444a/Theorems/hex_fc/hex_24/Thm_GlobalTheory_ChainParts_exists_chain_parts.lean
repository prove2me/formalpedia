-- Prove2me | Theorems.hex_fc.hex_24.Thm_GlobalTheory_ChainParts_exists_chain_parts
-- name    : GlobalTheory.ChainParts.exists_chain_parts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:21:27.444108+00:00
-- url     : https://prove2.me/theorems/fc2403bb-10bc-56ba-a3a2-6c98c41c5a08
-- title:
--   Chain Parts: exists chain parts
-- statement:
--   The Chain Parts construction uses the exists chain parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainPointsOfEqualChains.lean#L31-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainPointsOfEqualChains.lean#L31-L55

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_e8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactFunctorEquivariantChainStatement
import Definitions.hex_c3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingDualBasisExistsStatement
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentDecompositionDualBasisStatement
import Definitions.hex_c3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionFunctorLinearExactStatement
import Definitions.hex_a7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionVectorBundleRankStatement
import Definitions.hex_0d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFrobeniusLiftCompatStatement
import Definitions.hex_7f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootOfPDivisibilityNormalModelStatement
import Definitions.hex_23.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalModelBasisEmbeddingDecompStatement
import Definitions.hex_d6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalModelEmbeddingDecompUniqueStatement
import Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsOfEqualChains
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_BddArc_AbsSumAt_const
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_05.hex_ad.Thm_GlobalTheory_RelExp_HolAt_const
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_ZH_FrameNorm_Reg_const
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open scoped Classical
open GlobalTheory GlobalTheory.ChainParts

theorem GlobalTheory.ChainParts.exists_chain_parts {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
    [CharZero O] [CharP (ResidueField O) p] {B : Vert.Model O} (hB : GlobalTheory.IsNormalScheme B.X) {Λ : Type} [CommRing Λ]
    {o : ℕ} (Q : EqChain p B Λ o) {ι : Type} [Finite ι] [DecidableEq ι] (φ : ι → ι) {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (ev : ι → (Λ →+* O)) (cf : ι → Fin n → O) (hev : ∀ τ σ, ∑ k, cf τ k * ev σ (b k) = if σ = τ then 1 else 0)
    (hn : Nat.card ι = n) (hfr : ∀ τ k, ∃ v : O, cf (φ τ) k = cf τ k ^ p + p * v) :
    ∃ Ch : Chain p B φ o, ∀ τ,
      (∃ r vb vb' iso, Ch.lw τ = ⟨r, (partF (fun k => B.const (cf τ k)) b).obj Q.lw.E,
        (partF (fun k => B.const (cf τ k)) b).obj Q.lw.E', vb, vb', (partF (fun k => B.const (cf τ k)) b).map Q.lw.ψ, iso⟩) ∧
      (∃ r vb vb' iso, Ch.oo τ = ⟨r, (partF (fun k => B.const (cf τ k)) b).obj Q.oo.E,
        (partF (fun k => B.const (cf τ k)) b).obj Q.oo.E', vb, vb', (partF (fun k => B.const (cf τ k)) b).map Q.oo.ψ, iso⟩) := by sorry
