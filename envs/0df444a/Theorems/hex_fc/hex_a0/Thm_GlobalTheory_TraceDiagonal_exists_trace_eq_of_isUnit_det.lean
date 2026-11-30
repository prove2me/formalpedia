-- Prove2me | Theorems.hex_fc.hex_a0.Thm_GlobalTheory_TraceDiagonal_exists_trace_eq_of_isUnit_det
-- name    : GlobalTheory.TraceDiagonal.exists_trace_eq_of_isUnit_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:00:56.84407+00:00
-- url     : https://prove2.me/theorems/fca0cc31-f84a-5ecf-adad-07a66d6632cf
-- title:
--   Trace Diagonal: exists trace eq of is Unit det
-- statement:
--   The Trace Diagonal construction uses the exists trace eq of is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsTraceEqFormMulDiagonal.lean#L10-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsTraceEqFormMulDiagonal.lean#L10-L40

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_cf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitDetOfProductMapNeZero
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTraceEqFormMulDiagonal
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TraceDiagonal
open IsLocalRing
open scoped TensorProduct

theorem GlobalTheory.TraceDiagonal.exists_trace_eq_of_isUnit_det {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (b : Module.Basis (Fin d) A R) (M : Matrix (Fin d) (Fin d) A)
    (h : ∀ x : R, (∑ i, ∑ j, M i j • TensorProduct.tmul A (b i) (b j)) *
      (TensorProduct.tmul A x 1 - TensorProduct.tmul A 1 x) = 0) (hu : IsUnit M.det) :
    ∃ lam : R →ₗ[A] A, ∀ x : R,
      Algebra.trace A R x = lam (x * ∑ i, ∑ j, M i j • (b i * b j)) := by sorry
