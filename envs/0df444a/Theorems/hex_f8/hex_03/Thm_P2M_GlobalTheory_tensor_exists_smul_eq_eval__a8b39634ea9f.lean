-- Prove2me | Theorems.hex_f8.hex_03.Thm_P2M_GlobalTheory_tensor_exists_smul_eq_eval__a8b39634ea9f
-- name    : P2M_GlobalTheory_tensor_exists_smul_eq_eval__a8b39634ea9f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:41:01.511383+00:00
-- url     : https://prove2.me/theorems/f803db37-c101-4c00-b00c-5287e760d8ef
-- title:
--   P2 M Global Theory tensor exists smul eq eval  a8b39634ea9f: P2 M Global Theory tensor exists smul eq eval  a8b39634ea9f
-- statement:
--   The P2 M Global Theory tensor exists smul eq eval  a8b39634ea9f construction uses the P2 M Global Theory tensor exists smul eq eval  a8b39634ea9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisationMulEqAevalRoot.lean#L11-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisationMulEqAevalRoot.lean#L11-L55

import Mathlib
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapIntegralClosureTensorEq
import Definitions.hex_05.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationMulEqAevalRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory
open Polynomial TensorProduct

theorem P2M_GlobalTheory_tensor_exists_smul_eq_eval__a8b39634ea9f (S K L : Type) [CommRing S] [IsDomain S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L]
    [IsScalarTower S K L] [FiniteDimensional K L] (π : S) (e : ℕ) (D : Type) [CommRing D]
    [Algebra S D] (φ : D ≃ₐ[S] AdjoinRoot (X ^ e - C π)) (z : TensorProduct S D L) :
    ∃ (f : Polynomial (integralClosure S L)) (s : S), s ≠ 0 ∧
      algebraMap S (TensorProduct S D L) s * z =
        f.eval₂ ((Algebra.TensorProduct.includeRight (R := S) (A := D) (B := L)).comp
            (integralClosure S L).val).toRingHom
          (algebraMap D (TensorProduct S D L) (φ.symm (AdjoinRoot.root (X ^ e - C π)))) := by sorry

alias «GlobalTheory».«tensor_exists_smul_eq_eval₂» := P2M_GlobalTheory_tensor_exists_smul_eq_eval__a8b39634ea9f
