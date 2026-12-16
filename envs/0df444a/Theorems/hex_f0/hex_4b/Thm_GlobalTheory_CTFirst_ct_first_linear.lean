-- Prove2me | Theorems.hex_f0.hex_4b.Thm_GlobalTheory_CTFirst_ct_first_linear
-- name    : GlobalTheory.CTFirst.ct_first_linear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:35:38.528379+00:00
-- url     : https://prove2.me/theorems/f04b20da-397a-56f4-9bc5-668544912c6e
-- title:
--   CTFirst: ct first linear
-- statement:
--   The CTFirst construction uses the ct first linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCharacterCuspIntegral.lean#L52-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCharacterCuspIntegral.lean#L52-L192

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_38.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBis
import Definitions.hex_ed.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainExists
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_9c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryCountableDiscrete
import Definitions.hex_79.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermLeftUnipotentInvariant
import Definitions.hex_9d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterCuspIntegral
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
noncomputable section
open GlobalTheory GlobalTheory.CTFirst
open GlobalTheory.UnipCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.CTFirst.ct_first_linear : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) (α β : Chr F E) (za zb : ℝ),
    (∃ K : Set (unip σ W H), IsCompact K ∧ ∀ u : unip σ W H, ∃ γ ∈ (ratU σ W.J).subgroupOf (unip σ W H), γ * u ∈ K) →
    ∀ (t₀ : (AE F E)ˣ) (m₀ : UA σ W.J), IsLevi (W₁ := W₁) H t₀ 1 m₀ →
    (α t₀ : ℂ) * (((GlobalTheory.Doubling.absE F E t₀ : ℝ) ^ za : ℝ) : ℂ) ≠ (β t₀ : ℂ) * (((GlobalTheory.Doubling.absE F E t₀ : ℝ) ^ zb : ℝ) : ℂ) →
    ∃ (D : Submodule ℂ (UA σ W.J → ℂ)) (Λ : (UA σ W.J → ℂ) →ₗ[ℂ] (UA σ W.J → ℂ)),
      (∀ f fa fb : UA σ W.J → ℂ, Continuous f → (∀ γ ∈ ratU σ W.J, ∀ z, f (γ * z) = f z) →
        SplitZ W₁ H α β za zb f fa fb → f ∈ D ∧ Λ f = fa) ∧
      (∀ f ∈ D, ∀ y : UA σ W.J, (fun z => f (z * y)) ∈ D ∧ Λ (fun z => f (z * y)) = fun z => Λ f (z * y)) ∧
      ∀ f ∈ D, HasLaw W₁ H α za (Λ f) ∧ ∀ u ∈ unip σ W H, ∀ z, Λ f (u * z) = Λ f z := by sorry
