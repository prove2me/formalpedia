-- Prove2me | Theorems.hex_f4.hex_20.Thm_KhuranaMittal2026_herstein_false_of_example
-- name    : KhuranaMittal2026.herstein_false_of_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:02:18.090037+00:00
-- url     : https://prove2.me/theorems/f420a701-1878-5147-a76b-cf1073fef565
-- title:
--   A non-commutative unit-central ring with stable range one refutes Herstein's conjecture
-- statement:
--   If some ring in Type is unit-central, has stable range one, and is not commutative, then Herstein's conjecture fails.
-- source:
--   D. Khurana and S. Mittal, Unit-central rings with stable range one, arXiv:2612.21484 (2026), Section 1, after Proposition 1.1

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib

namespace KhuranaMittal2026

theorem herstein_false_of_example
    (h : ∃ (R : Type) (_ : Ring R), UnitCentral R ∧ StableRangeOne R ∧ ∃ a b : R, a * b ≠ b * a) :
    ¬ HersteinConjecture := by
  sorry

end KhuranaMittal2026
