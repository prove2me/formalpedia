-- Prove2me | Theorems.hex_f1.hex_28.Thm_GlobalTheory_T_nablaSq_upperEigenvector_weight_eq_highest
-- name    : GlobalTheory.T.nablaSq_upperEigenvector_weight_eq_highest
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:36:53.289456+00:00
-- url     : https://prove2.me/theorems/f1283de0-f37d-5c02-b528-2225aa88998e
-- title:
--   T: nabla Sq upper Eigenvector weight eq highest
-- statement:
--   The T construction uses the nabla Sq upper Eigenvector weight eq highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NablaSqUpperEigenvectorWeightEqHighestStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NablaSqUpperEigenvectorWeightEqHighestStatement.lean#L7-L11

import Mathlib
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NablaSqUpperEigenvectorWeightEqHighest
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_6b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NablaSqUpperEigenvectorWeightEqHighestStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nablaSq_upperEigenvector_weight_eq_highest : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (lam0 : DomWeight n) (mu : Fin n → ℤ)
    (f : MvPolynomial (Fin n × Fin n) K), f ∈ nablaSq K n lam0 → f ≠ 0 →
    (∀ B : GL (Fin n) K, (B : Matrix (Fin n) (Fin n) K).BlockTriangular id →
      sqAct K n lam0 B f = (∏ a, (B : Matrix (Fin n) (Fin n) K) a a ^ mu a) • f) → mu = lam0.w := by sorry
