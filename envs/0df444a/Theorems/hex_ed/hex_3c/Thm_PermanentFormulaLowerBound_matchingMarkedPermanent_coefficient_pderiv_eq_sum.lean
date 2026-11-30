-- Prove2me | Theorems.hex_ed.hex_3c.Thm_PermanentFormulaLowerBound_matchingMarkedPermanent_coefficient_pderiv_eq_sum
-- name    : PermanentFormulaLowerBound.matchingMarkedPermanent_coefficient_pderiv_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:41.96597+00:00
-- url     : https://prove2.me/theorems/ed3c0ed7-deb9-4a20-9412-1b95d3e9cc67
-- title:
--   PermanentFormulaLowerBound.matchingMarkedPermanent_coefficient_pderiv_eq_sum
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentFormulaLowerBound
universe u v w
open scoped BigOperators Kronecker Matrix IntermediateField.algebraAdjoinAdjoin

theorem PermanentFormulaLowerBound.matchingMarkedPermanent_coefficient_pderiv_eq_sum
    {n : ℕ} {Y : Type u} [DecidableEq Y]
    (d : Y ↪ Fin n × Fin n)
    (α : Y →₀ ℕ) (z : matchingOutside d) :
    MvPolynomial.pderiv z
        (coefficientPolynomial (matchingMarkedPermanent d) α) =
      ∑ σ : Equiv.Perm (Fin n),
        if matchingPermutationExponent d σ = α then
          MvPolynomial.pderiv z
            (matchingPermutationOutsideProduct d σ)
        else 0 := by sorry
