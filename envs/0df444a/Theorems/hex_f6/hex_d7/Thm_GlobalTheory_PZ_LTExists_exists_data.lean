-- Prove2me | Theorems.hex_f6.hex_d7.Thm_GlobalTheory_PZ_LTExists_exists_data
-- name    : GlobalTheory.PZ.LTExists.exists_data
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:07:08.502367+00:00
-- url     : https://prove2.me/theorems/f6d73629-4884-51ba-b477-0bd33d8aa4c9
-- title:
--   LTExists: exists data
-- statement:
--   The LTExists construction uses the exists data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramified.lean#L51-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramified.lean#L51-L130

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramified
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup IntermediateField
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExists
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {Ω : Type} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra F Ω] [ValuativeExtension F Ω] [Algebra.IsAlgebraic F Ω]

theorem GlobalTheory.PZ.LTExists.exists_data [IsAlgClosed Ω] [Normal F Ω] {π : 𝒪[F]} (hπ : Irreducible π) :
    ∃ (χ : (Ω ≃ₐ[F] Ω) →* 𝒪[F]ˣ) (z : ℕ → Ω), z 0 = 0 ∧ z 1 ≠ 0 ∧
      (∀ n, algebraMap F Ω (π : F) * z (n + 1) + z (n + 1) ^ Nat.card 𝓀[F] = z n) ∧
      ∀ g, ∃ φ : PowerSeries 𝒪[F], PowerSeries.constantCoeff φ = 0 ∧
        PowerSeries.coeff 1 φ = χ g ∧
        PowerSeries.C π * φ + φ ^ Nat.card 𝓀[F] =
          PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ Nat.card 𝓀[F]) φ ∧
        ∀ n, HasSum (fun k => algebraMap F Ω ((PowerSeries.coeff k φ : 𝒪[F]) : F) * z n ^ k)
          (g (z n)) := by sorry
