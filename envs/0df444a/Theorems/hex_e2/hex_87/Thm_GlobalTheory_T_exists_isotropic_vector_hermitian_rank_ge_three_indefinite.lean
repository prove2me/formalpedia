-- Prove2me | Theorems.hex_e2.hex_87.Thm_GlobalTheory_T_exists_isotropic_vector_hermitian_rank_ge_three_indefinite
-- name    : GlobalTheory.T.exists_isotropic_vector_hermitian_rank_ge_three_indefinite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:31:17.118368+00:00
-- url     : https://prove2.me/theorems/e287dff1-71f1-55ca-9d4a-807e035aca70
-- title:
--   T: exists isotropic vector hermitian rank ge three indefinite
-- statement:
--   The T construction uses the exists isotropic vector hermitian rank ge three indefinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicVectorHermitianRankGeThreeIndefinStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicVectorHermitianRankGeThreeIndefinStatement.lean#L10-L13

import Mathlib
import Definitions.hex_c4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorHermitianRankGeThreeIndefin
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorHermitianRankGeThreeIndefinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isotropic_vector_hermitian_rank_ge_three_indefinite : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ (n : ℕ) (Y : Spc F E n) (r s : ℕ), 3 ≤ n → 1 ≤ r → 1 ≤ s → Y.IsHerm σ B r s →
    ∃ x : Fin n → E, x ≠ 0 ∧ form σ Y.J x x = 0 := by sorry
