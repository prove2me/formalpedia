-- Prove2me | Theorems.hex_f8.hex_ac.Thm_GlobalTheory_T_evalComplexPoly_eq_zero_on_ratZariskiClosure
-- name    : GlobalTheory.T.evalComplexPoly_eq_zero_on_ratZariskiClosure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:56.083118+00:00
-- url     : https://prove2.me/theorems/f8ac98d7-868e-52e9-a03b-5a8fc9da51e3
-- title:
--   T: eval Complex Poly eq zero on rat Zariski Closure
-- statement:
--   The T construction uses the eval Complex Poly eq zero on rat Zariski Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/EvalComplexPolyEqZeroOnRatZariskiClosureStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/EvalComplexPolyEqZeroOnRatZariskiClosureStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EvalComplexPolyEqZeroOnRatZariskiClosure
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EvalComplexPolyEqZeroOnRatZariskiClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.evalComplexPoly_eq_zero_on_ratZariskiClosure : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), (∀ σ : ℂ ≃+* ℂ, ∀ g ∈ Γ, g.map σ ∈ Γ) → ∀ f : MvPolynomial (ι × ι) ℂ, (∀ g ∈ Γ, evC f g = 0) → ∀ y ∈ pts Γ ℂ, evC f y = 0 := by sorry
