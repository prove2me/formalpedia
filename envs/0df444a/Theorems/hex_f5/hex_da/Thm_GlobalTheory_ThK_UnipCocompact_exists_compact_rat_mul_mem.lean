-- Prove2me | Theorems.hex_f5.hex_da.Thm_GlobalTheory_ThK_UnipCocompact_exists_compact_rat_mul_mem
-- name    : GlobalTheory.ThK.UnipCocompact.exists_compact_rat_mul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:12:49.396878+00:00
-- url     : https://prove2.me/theorems/f5daa079-dda1-5ba2-8034-58d765793322
-- title:
--   Unip Cocompact: exists compact rat mul mem
-- statement:
--   The Unip Cocompact construction uses the exists compact rat mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCompactFundamentalSet.lean#L25-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCompactFundamentalSet.lean#L25-L102

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_35.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnip
import Definitions.hex_a7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactPreimage
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceAdelicCmExtension
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
import Definitions.hex_f1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverseStatement
import Definitions.hex_d1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjectiveStatement
import Definitions.hex_c7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinatesStatement
import Definitions.hex_2a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDeterminedStatement
import Definitions.hex_52.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCompactFundamentalSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipCocompact
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.UnipDom
open GlobalTheory.Doubling (absE)

theorem GlobalTheory.ThK.UnipCocompact.exists_compact_rat_mul_mem : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ →
    ∃ K : Set (unip σ G.W H'), IsCompact K ∧ ∀ u : unip σ G.W H', ∃ γ ∈ (ratU σ G.W.J).subgroupOf (unip σ G.W H'), γ * u ∈ K := by sorry
