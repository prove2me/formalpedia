-- Prove2me | Theorems.hex_f1.hex_80.Thm_GlobalTheory_ThK_CuspTransfer_continuous_of_closed_coords
-- name    : GlobalTheory.ThK.CuspTransfer.continuous_of_closed_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:38:16.290841+00:00
-- url     : https://prove2.me/theorems/f180e40e-42d4-5716-817e-a6b305f39229
-- title:
--   Cusp Transfer: continuous of closed coords
-- statement:
--   The Cusp Transfer construction uses the continuous of closed coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOfClosedCoords.lean#L21-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOfClosedCoords.lean#L21-L46

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_18.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfClosedCoords
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspTransfer

theorem GlobalTheory.ThK.CuspTransfer.continuous_of_closed_coords {G S B : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace S] [TopologicalSpace B] {Kc : Set G} (hK : IsCompact Kc) {e : S → B} (he : IsClosedEmbedding e)
    {c : G → B} (hc : Continuous c) {T : Set (G × S)} (hT : IsClosed T) (hec : ∀ q ∈ T, e q.2 = c q.1)
    {Φ : S × Kc → ℂ} (hΦ : Continuous Φ) {Ψ : G → ℂ} (hs : ∀ g, ∃ q ∈ T, ∃ k ∈ Kc, g = q.1 * k)
    (hΨ : ∀ q ∈ T, ∀ k : Kc, Ψ (q.1 * k) = Φ (q.2, k)) : Continuous Ψ := by sorry
