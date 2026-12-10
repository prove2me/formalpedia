-- Prove2me | Theorems.hex_db.hex_b4.Thm_RamanujanLostNotebook_PartI_lemma_1_10_2_p01
-- name    : RamanujanLostNotebook.PartI.lemma_1_10_2_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:59.532208+00:00
-- url     : https://prove2.me/theorems/dbb458e1-2110-4266-84ab-6add8fe9a68e
-- title:
--   Conjugation of principal square roots
-- statement:
--   Notation: ramanujanTheta(a,b) is the sum over integer n of a^(n(n+1)/2)*b^(n(n-1)/2); qPochInf(a,z) is the product over nonnegative n of (1-a*z^n); eulerF(z)=qPochInf(z,z). ch1SquareRoot and ch1CubeRoot are principal complex roots, including zero. Conjugation of principal square roots. For all parameters satisfying (a b c d : ℝ) (omega : ℂ) (hw : IsPrimitiveRoot omega 3) (hcut : b ≠ 0 ∨ 0 ≤ a) (h : ch1SquareRoot ((a : ℂ) + (b : ℂ) * omega) = (c : ℂ) + (d : ℂ) * Complex.I), the assertion is ch1SquareRoot ((a : ℂ) + (b : ℂ) * omega ^ 2) = (c : ℂ) - (d : ℂ) * Complex.I. Differs from the printed source: we add b≠0 or a≥0 to exclude the negative-real branch cut. At a=-1,b=0,c=0,d=1 both principal roots are i, not conjugates. This correction is ours. The independent pre-compile audit confirms the typed branch guard is supported on its stated domain: printed maximum scaled residual 1.45e-81 (80 agreeing decimal digits), typed maximum scaled residual 1.45e-81 (80 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we add b≠0 or a≥0 to exclude the negative-real branch cut. At a=-1,b=0,c=0,d=1 both principal roots are i, not conjugates. This correction is ours. The independent pre-compile audit confirms the typed branch guard is supported on its stated domain: printed maximum scaled residual 1.45e-81 (80 agreeing decimal digits), typed maximum scaled residual 1.45e-81 (80 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.10.2, p. 46, unnumbered.

import Mathlib
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot

namespace RamanujanLostNotebook.PartI
theorem lemma_1_10_2_p01 (a b c d : ℝ) (omega : ℂ) (hw : IsPrimitiveRoot omega 3) (hcut : b ≠ 0 ∨ 0 ≤ a) (h : ch1SquareRoot ((a : ℂ) + (b : ℂ) * omega) = (c : ℂ) + (d : ℂ) * Complex.I) :
    ch1SquareRoot ((a : ℂ) + (b : ℂ) * omega ^ 2) = (c : ℂ) - (d : ℂ) * Complex.I := by sorry
end RamanujanLostNotebook.PartI
