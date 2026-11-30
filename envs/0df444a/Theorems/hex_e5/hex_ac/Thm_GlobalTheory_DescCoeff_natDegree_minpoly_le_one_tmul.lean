-- Prove2me | Theorems.hex_e5.hex_ac.Thm_GlobalTheory_DescCoeff_natDegree_minpoly_le_one_tmul
-- name    : GlobalTheory.DescCoeff.natDegree_minpoly_le_one_tmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:26.949402+00:00
-- url     : https://prove2.me/theorems/e5ac0df4-173a-42fb-b0d4-4937ee8762df
-- title:
--   Desc Coeff: nat Degree minpoly le one tmul
-- statement:
--   The Desc Coeff construction uses the nat Degree minpoly le one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffMinpolyMemAdicCompletionIntegers.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffMinpolyMemAdicCompletionIntegers.lean#L7-L26

import Mathlib
import Definitions.hex_f0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMinpolyMemAdicCompletionIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open Polynomial
open GlobalTheory GlobalTheory.DescCoeff

theorem GlobalTheory.DescCoeff.natDegree_minpoly_le_one_tmul {F A : Type} [Field F] [Ring A] [Algebra F A] (K : Type)
    [Field K] [Algebra F K] (g : A) (hK : IsIntegral K ((1 : K) ⊗ₜ[F] g)) :
    (minpoly F g).natDegree ≤ (minpoly K ((1 : K) ⊗ₜ[F] g)).natDegree := by sorry
