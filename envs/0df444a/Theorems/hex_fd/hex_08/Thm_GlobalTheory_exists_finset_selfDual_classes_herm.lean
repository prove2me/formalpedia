-- Prove2me | Theorems.hex_fd.hex_08.Thm_GlobalTheory_exists_finset_selfDual_classes_herm
-- name    : GlobalTheory.exists_finset_selfDual_classes_herm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:33:17.773172+00:00
-- url     : https://prove2.me/theorems/fd085ddb-c599-5a24-bd1e-42367b8367a2
-- title:
--   Global Theory: exists finset self Dual classes herm
-- statement:
--   The Global Theory construction uses the exists finset self Dual classes herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L578-L608
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L578-L608

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}

theorem GlobalTheory.exists_finset_selfDual_classes_herm (G : Matrix (Fin r) (Fin r) K)
    (hG : ∀ a b, cc (G a b) = G b a) :
    ∃ 𝒮 : Finset (Submodule (𝓞 K) (Fin r → K)),
      (∀ L ∈ 𝒮, IsLattice L ∧ (∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ (herm G x y)) ∧
        ∀ x, (∀ y ∈ L, IsIntegral ℤ (herm G x y)) → x ∈ L) ∧
      (∀ L, IsLattice L → (∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ (herm G x y)) →
        (∀ x, (∀ y ∈ L, IsIntegral ℤ (herm G x y)) → x ∈ L) → ∃ L₀ ∈ 𝒮, ∃ γ : GL (Fin r) K,
        (∀ x y, herm G ((γ : Matrix (Fin r) (Fin r) K) *ᵥ x)
          ((γ : Matrix (Fin r) (Fin r) K) *ᵥ y) = herm G x y) ∧
        ∀ x, x ∈ L₀ ↔ (γ : Matrix (Fin r) (Fin r) K) *ᵥ x ∈ L) ∧
      (𝒮.card : ℝ) ≤
        (1 + 2 * max 1 ((2 * fdeg K * r : ℝ) ^ 4 * dE K ^ 2 / (4 * fdeg K))) ^
            (2 * fdeg K * r ^ 2) *
          (r * max 1 ((2 * fdeg K * r : ℝ) ^ 4 * dE K ^ 2 / (4 * fdeg K))) ^
            (2 * fdeg K * r ^ 2) ∧
      ∀ ℓ M : ℝ, 16 ≤ fdeg K → 2 ≤ ℓ → Real.log (dE K) ≤ 4 * fdeg K * ℓ → Real.log r ≤ ℓ →
        Real.log (fdeg K) ≤ 2 * ℓ → 0 < M → Real.log M ≤ 30 * ℓ →
        M ^ (2 * fdeg K * r ^ 2) * 𝒮.card ≤ Real.exp (20 * (fdeg K * r * ℓ) ^ 2) ∧
        Real.log (M ^ (2 * fdeg K * r ^ 2) * 𝒮.card) ≤ 41 * (fdeg K * r * ℓ) ^ 2 := by sorry
