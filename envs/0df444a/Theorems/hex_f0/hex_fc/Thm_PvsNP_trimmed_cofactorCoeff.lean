-- Prove2me | Theorems.hex_f0.hex_fc.Thm_PvsNP_trimmed_cofactorCoeff
-- name    : PvsNP.trimmed_cofactorCoeff
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T10:04:05.195052+00:00
-- url     : https://prove2.me/theorems/f0fc5d13-ba4b-5c5e-b062-23f11b79d443
-- title:
--   Restoring Boolean cofactor coefficients under a degree budget
-- statement:
--   Split a Boolean monomial into disjoint restored and residual coordinates. Suppose the stored evaluations of the subset-sum coefficient transform are correct whenever the number of fixed one bits plus the residual monomial size is at most the budget. The restored coefficient equals the sum of the stored coefficients over the subsets of the restored coordinates, provided the fixed one bits and the full monomial fit the budget. Over characteristic two the transform gives the actual multilinear Boolean coefficients.
-- source:
--   Degree-trimmed Boolean cofactor arithmetic in PvsNPTrimmedCofactorCoefficients.lean.

import Mathlib

set_option autoImplicit false

theorem PvsNP.trimmed_cofactorCoeff {I A : Type} [DecidableEq I] [AddCommMonoid A] (f : Finset I → A) (stored : Finset I → Finset I → A)
    (pin restored residual : Finset I) (limit : ℕ)
    (apart : Disjoint restored residual)
    (fit : pin.card + (restored ∪ residual).card ≤ limit)
    (valid : ∀ p monomial, p.card + monomial.card ≤ limit →
      stored p monomial = (∑ probe ∈ monomial.powerset, f (p ∪ probe))) :
    (∑ probe ∈ restored.powerset, stored (pin ∪ probe) residual) =
      ∑ probe ∈ (restored ∪ residual).powerset, f (pin ∪ probe) := by sorry
