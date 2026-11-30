-- Prove2me | Theorems.hex_ff.hex_da.Thm_GlobalTheory_T_exists_mul_eq_aeval_root_normalisation
-- name    : GlobalTheory.T.exists_mul_eq_aeval_root_normalisation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:09.727231+00:00
-- url     : https://prove2.me/theorems/ffda236f-2395-5305-b7a8-acd188ade5f7
-- title:
--   T: exists mul eq aeval root normalisation
-- statement:
--   The T construction uses the exists mul eq aeval root normalisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisationMulEqAevalRootStatement.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisationMulEqAevalRootStatement.lean#L9-L18

import Mathlib
import Definitions.hex_05.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationMulEqAevalRoot
import Mathlib
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapIntegralClosureTensorEq
import Definitions.hex_ec.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationMulEqAevalRootStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_mul_eq_aeval_root_normalisation : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D]
    (φ : D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π))
    (b : integralClosure D (TensorProduct S D L)),
    ∃ (f : Polynomial (integralClosure S L)) (s : S), s ≠ 0 ∧
      algebraMap S (integralClosure D (TensorProduct S D L)) s * b =
        Polynomial.aeval (algebraMap D (integralClosure D (TensorProduct S D L))
          (φ.symm (AdjoinRoot.root (Polynomial.X ^ e - Polynomial.C π)))) f := by sorry
