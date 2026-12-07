-- Prove2me | Theorems.hex_e0.hex_33.Thm_GlobalTheory_StdPairLoc_integrand_eq
-- name    : GlobalTheory.StdPairLoc.integrand_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:03:21.599884+00:00
-- url     : https://prove2.me/theorems/e033d8c7-4370-57eb-ae08-8a4b47c4a465
-- title:
--   Std Pair Loc: integrand eq
-- statement:
--   The Std Pair Loc construction uses the integrand eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFrameBlocksDetAndNegTranspose.lean#L58-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFrameBlocksDetAndNegTranspose.lean#L58-L91

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_1a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFrameBlocksDetAndNegTranspose
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.StdPairLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.StdPairLoc.integrand_eq {n p : ℕ} (ν : kˣ →* ℂˣ) (s : kˣ) (z : ℂ) (N : Matrix (Fin n) (Fin p) k) (g₁ g : GL (Fin n) k)
    (Φv : ℂ)
    (hpos : ∀ h : (g.val * g₁.val).det ≠ 0 ∧ IsGLO (g.val * g₁.val) ∧ ∀ i j, (g.val * N) i j ∈ cball s,
      Φv = (((ν (Units.mk0 _ h.1))⁻¹ : ℂˣ) : ℂ))
    (hneg : ¬ ((g.val * g₁.val).det ≠ 0 ∧ IsGLO (g.val * g₁.val) ∧ ∀ i j, (g.val * N) i j ∈ cball s) → Φv = 0) :
    Φv * (ν (gdet g) : ℂ) * apow (gdet g) z =
      ((fun g => g * g₁) ⁻¹' (KO k (Fin n) : Set (GL (Fin n) k))).indicator (fun _ =>
        (((ν (gdet g₁))⁻¹ : ℂˣ) : ℂ) * apow (gdet g₁) (-z) *
          Set.indicator {M : Matrix (Fin n) (Fin p) k | ∀ i j, M i j ∈ cball s} 1 ((g₁⁻¹).val * N)) g := by sorry
