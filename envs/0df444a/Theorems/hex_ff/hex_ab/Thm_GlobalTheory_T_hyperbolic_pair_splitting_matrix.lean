-- Prove2me | Theorems.hex_ff.hex_ab.Thm_GlobalTheory_T_hyperbolic_pair_splitting_matrix
-- name    : GlobalTheory.T.hyperbolic_pair_splitting_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:07:01.185483+00:00
-- url     : https://prove2.me/theorems/ffabc790-870b-53a1-93a0-38e76050df41
-- title:
--   T: hyperbolic pair splitting matrix
-- statement:
--   The T construction uses the hyperbolic pair splitting matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPairSplittingMatrixStatement.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPairSplittingMatrixStatement.lean#L10-L21

import Mathlib
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairSplittingMatrix
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_60.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairSplittingMatrixStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hyperbolic_pair_splitting_matrix : ∀ {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (n₁ : ℕ) (J : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) E)
    (J₁ : Matrix (Fin n₁) (Fin n₁) E) (x y : Fin (n₁ + 2) → E) (ι : Matrix (Fin (n₁ + 2)) (Fin n₁) E)
    (P : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) E),
    (∀ a, σ (σ a) = a) → (∀ i j, σ (J j i) = J i j) → J₁.det ≠ 0 → form σ J x x = 0 → form σ J y y = 0 → form σ J x y = 1 →
    (∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) → ιᵀ * J * ι.map σ = J₁ →
    (∀ r i, P r (Fin.castAdd 2 i) = ι r i) → (∀ r, P r (Fin.natAdd n₁ 0) = x r) → (∀ r, P r (Fin.natAdd n₁ 1) = y r) →
    P.det ≠ 0 ∧ (∀ i i', (Pᵀ * J * P.map σ) (Fin.castAdd 2 i) (Fin.castAdd 2 i') = J₁ i i') ∧
      (∀ i t, (Pᵀ * J * P.map σ) (Fin.castAdd 2 i) (Fin.natAdd n₁ t) = 0) ∧
      (∀ t i, (Pᵀ * J * P.map σ) (Fin.natAdd n₁ t) (Fin.castAdd 2 i) = 0) ∧
      (Pᵀ * J * P.map σ) (Fin.natAdd n₁ 0) (Fin.natAdd n₁ 0) = 0 ∧ (Pᵀ * J * P.map σ) (Fin.natAdd n₁ 1) (Fin.natAdd n₁ 1) = 0 ∧
      (Pᵀ * J * P.map σ) (Fin.natAdd n₁ 0) (Fin.natAdd n₁ 1) = 1 ∧ (Pᵀ * J * P.map σ) (Fin.natAdd n₁ 1) (Fin.natAdd n₁ 0) = 1 := by sorry
