-- Prove2me | Theorems.hex_ee.hex_72.Thm_GlobalTheory_NormSum_exists_detIdeal_abstract
-- name    : GlobalTheory.NormSum.exists_detIdeal_abstract
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:03:53.488894+00:00
-- url     : https://prove2.me/theorems/ee72fa51-a9ad-5e16-b4d1-05b5aebb5ee7
-- title:
--   Norm Sum: exists det Ideal abstract
-- statement:
--   The Norm Sum construction uses the exists det Ideal abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDeterminantIdealHermitianLatticeBasis.lean#L9-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDeterminantIdealHermitianLatticeBasis.lean#L9-L77

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDeterminantIdealHermitianLatticeBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum

theorem GlobalTheory.NormSum.exists_detIdeal_abstract {R K V ι : Type} [CommRing R] [CommRing K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (B : V → V →ₗ[K] K) (hB : ∀ (s : ℕ) (y x : V), B ((s : K) • y) x = (s : K) * B y x)
    (Y : Set V) (b₀ : ι → V)
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, B y x ∈ (algebraMap R K).range)
    (h0 : ∀ i, ∃ s : ℕ, 0 < s ∧ (s : K) • b₀ i ∈ Y) :
    ∃ I : Submodule R K, (∃ n : ℕ, 0 < n ∧ ∀ x ∈ I, (n : K) * x ∈ (algebraMap R K).range) ∧
      ∀ (p : ℕ) (b : ι → V), (∀ i, ∃ s : ℕ, Nat.Coprime s p ∧ (s : K) • b i ∈ Y) →
        (∀ y ∈ Y, ∃ s : ℕ, Nat.Coprime s p ∧ ∃ c : ι → R,
          (s : K) • y = ∑ i, algebraMap R K (c i) • b i) →
        (∃ s : ℕ, Nat.Coprime s p ∧ (s : K) * (Matrix.of fun i j => B (b₀ i) (b j)).det ∈ I) ∧
        ∀ x ∈ I, ∃ (s : ℕ) (c : R), Nat.Coprime s p ∧
          (s : K) * x = algebraMap R K c * (Matrix.of fun i j => B (b₀ i) (b j)).det := by sorry
