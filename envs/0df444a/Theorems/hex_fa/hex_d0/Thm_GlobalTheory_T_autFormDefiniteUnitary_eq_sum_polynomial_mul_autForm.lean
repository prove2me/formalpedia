-- Prove2me | Theorems.hex_fa.hex_d0.Thm_GlobalTheory_T_autFormDefiniteUnitary_eq_sum_polynomial_mul_autForm
-- name    : GlobalTheory.T.autFormDefiniteUnitary_eq_sum_polynomial_mul_autForm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:09.200262+00:00
-- url     : https://prove2.me/theorems/fad0beb5-ec5a-5e81-92e3-b2afe82934d2
-- title:
--   T: aut Form Definite Unitary eq sum polynomial mul aut Form
-- statement:
--   The T construction uses the aut Form Definite Unitary eq sum polynomial mul aut Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AutFormDefiniteUnitaryEqSumPolynomialMulAutFormStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AutFormDefiniteUnitaryEqSumPolynomialMulAutFormStatement.lean#L6-L7

import Mathlib
import Definitions.hex_91.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AutFormDefiniteUnitaryEqSumPolynomialMulAutForm
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_77.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AutFormDefiniteUnitaryEqSumPolynomialMulAutFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.autFormDefiniteUnitary_eq_sum_polynomial_mul_autForm : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (φ : UA E n → ℂ), IsAutFormU φ → ∃ (m : ℕ) (p : Fin m → infU E n → ℂ) (e : Fin m → UA E n → ℂ), (∀ i, p i ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j} ∧ IsAutFormU (e i)) ∧ ∀ (k : infU E n) (g : UA E n), φ (g * k) = ∑ i, p i k * e i g := by sorry
