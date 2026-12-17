-- Prove2me | Theorems.hex_e7.hex_39.Thm_GlobalTheory_SeriesTie_LevelInv_ser_right_inv_levelK
-- name    : GlobalTheory.SeriesTie.LevelInv.ser_right_inv_levelK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:37:29.151015+00:00
-- url     : https://prove2.me/theorems/e7396c54-404e-59f7-b761-df832abcb593
-- title:
--   Level Inv: ser right inv level K
-- statement:
--   The Level Inv construction uses the ser right inv level K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftDatumThetaSeriesRightInvariantCoreLevel.lean#L48-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftDatumThetaSeriesRightInvariantCoreLevel.lean#L48-L74

import Mathlib
import Definitions.hex_39.hex_02.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRatScalarMulIff
import Definitions.hex_df.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsScaleOfChar
import Definitions.hex_ae.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjFunBaseRoot
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodCoverGalois
import Definitions.hex_46.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateFormsThetaLiftEqThetaSeriesStatement
import Definitions.hex_d3.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HolomorphicSectionsSpanRestrictionStatement
import Definitions.hex_87.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpanCuspFormsBaseTupleSecondFieldStatement
import Definitions.hex_c2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemOfForallRingEquivFixed
import Definitions.hex_8e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CurveOverOfRayFieldAny
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_42.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspSectionsLeSpanAlgebraicCuspForms
import Definitions.hex_59.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KapTopLastPosRun
import Definitions.hex_55.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffSpaceLevelFixesFockVectors
import Definitions.hex_ab.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompatStatement
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_bc.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftDatumThetaSeriesRightInvariantCoreLevel
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2c.hex_f6.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_sg0
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.IndefR.Links IsDedekindDomain NumberField GlobalTheory.ExportSeries Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels GlobalTheory.ConjTwist
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.SeriesTie GlobalTheory.SeriesTie.LevelInv

theorem GlobalTheory.SeriesTie.LevelInv.ser_right_inv_levelK : ∀ (D : D7) (Γ : Type) [Group Γ] [Fintype Γ] (Pl0 I0 T0 : Type) (A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T0 D.R.m), GlobalTheory.NT.RayField → ∀ (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (Rl : RealDat3 D A3 T.Q.c.F) (cG : G0 Rl.Pg D.R.r ≃* G0g D.nd) (S : NX.RatDat D.ntw) (YS : NX.NExpRealS Rl cG S) (F : Face D A3.A) (κ : ∀ j : Fin D.R.m, WeightFamilies.Wt D ((j : ℕ) + 1)) (v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec) (O : ∀ j, OMDat T.toCore Rl.toRealDat j Unit (fun _ => A3.A.μ0)), LawsJ T → GlobalTheory.Hk3.Core Rl.toRealDat F → Nonempty (FWTie T Rl.toRealDat κ v₀) → TieIn T Rl.toRealDat κ v₀ → IoExt Rl.toRealDat → QGuard Rl.toRealDat → IsGalois ℚ D.LL0 → Formalism.L2.Host.ValLL0 D Rl.C → RayIn D (D.host.g 0 * D.host.g 1 * D.host.pde * D.host.pde') (embLL0 D).fieldRange → (∀ (k : Fin 2) (z : ℂ), z ^ (D.host.g k * (D.host.g k - 1)) = 1 → z ∈ (embLL0 D).fieldRange) → ∀ (j : Fin D.R.m) (hV : T.V ((j : ℕ) + 1) T.σ₀ = Wc D j), OMPins T Rl.toRealDat κ v₀ O j → GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues.FramePin T Rl.toRealDat j T.σ₀ hV → ∀ (u : ∀ ρ, lowT (Rl.MW j (sg0 D A3.A)) ρ) (h : GA D (Vc D j)), h ∈ GfC (Vc D j) → ∀ (w : (Rl.cV j).W) (a : ℂ) (φ : GA D (T.V ((j : ℕ) + 1) T.σ₀) → ℂ), castDict hV φ = (fun g => a * ser Rl.toRealDat j A3.A.μ0 (Rl.vP j A3.A.μ0) u h w g) → ∀ k ∈ T.Kf ((j : ℕ) + 1) T.σ₀, ∀ g, φ (g * k) = φ g := by sorry
