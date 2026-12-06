-- Prove2me | Theorems.hex_fa.hex_1c.Thm_GlobalTheory_StdPar_PlaneStep_mem_colPerp
-- name    : GlobalTheory.StdPar.PlaneStep.mem_colPerp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:34:07.020571+00:00
-- url     : https://prove2.me/theorems/fa1c799d-0021-54d9-8e61-13cd14fd3722
-- title:
--   Plane Step: mem col Perp
-- statement:
--   The Plane Step construction uses the mem col Perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneUnipotentIntegral.lean#L119-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneUnipotentIntegral.lean#L119-L150

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_1e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentMono
import Definitions.hex_13.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneUnipotentIntegral
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open Matrix
noncomputable section
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.PlaneStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n n₁ r : ℕ} {H : Plane E n n₁}

theorem GlobalTheory.StdPar.PlaneStep.mem_colPerp (hσ : ∀ x, σ (σ x) = x) {W : Matrix (Fin n) (Fin n) E} (hsk : ∀ i j, σ (W j i) = -W i j)
    (hι : ∀ u, form σ W (H.ι *ᵥ u) H.x = 0 ∧ form σ W (H.ι *ᵥ u) H.y = 0) {W₁ : Matrix (Fin n₁) (Fin n₁) E}
    (hJ₁ : H.ιᵀ * W * H.ι.map σ = W₁) (c : E) {X' : Matrix (Fin n) (Fin (r + 1)) E} {Xf : Matrix (Fin n₁) (Fin r) E}
    (hX0 : ∀ k, X' k 0 = H.x k) (hXs : ∀ (k : Fin n) (i : Fin r), X' k i.succ = (H.ι * Xf) k i) (K : Set (Fin r))
    {z : Fin n₁ → AE F E} (hz : z ∈ colPerp σ (c • W₁.map σ) Xf K) :
    incM F H.ι *ᵥ z ∈ colPerp σ (c • W.map σ) X' (insert 0 (Fin.succ '' K)) := by sorry
