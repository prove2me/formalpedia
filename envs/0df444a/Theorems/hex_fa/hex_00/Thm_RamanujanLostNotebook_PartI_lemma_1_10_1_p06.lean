-- Prove2me | Theorems.hex_fa.hex_00.Thm_RamanujanLostNotebook_PartI_lemma_1_10_1_p06
-- name    : RamanujanLostNotebook.PartI.lemma_1_10_1_p06
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:23:58.874985+00:00
-- url     : https://prove2.me/theorems/fa00f970-ba52-4f81-b473-c32963e57274
-- title:
--   Local minus radical identity with negative outer root
-- statement:
--   Lemma 1.10.1, minus case of (1.10.11), printed p.45/PDF p.56. Local minus radical identity with negative outer root. Here qC is q cast to ℂ; v=ch1R(3 log q), rho=eulerF(qC³)²/(qC eulerF(qC¹⁵)²), omega=exp(2πi/3); A1 and A2 are the omega and omega² radicands, B is the common term, and C is the displayed nested-radical term. ch1SquareRoot is the principal complex root. The exact Lean proposition is:
--    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q : ℝ, 0 < q → q < ε →
--    let qC : ℂ := q
--    let v : ℂ := ch1R (3 * (Real.log q : ℂ))
--    let rho : ℂ := eulerF (qC ^ 3) ^ 2 / (qC * eulerF (qC ^ 15) ^ 2)
--    let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
--    let A1 : ℂ := 1 / v ^ 6 - (8 + 4 * rho * omega) / v
--    let A2 : ℂ := 1 / v ^ 6 - (8 + 4 * rho * omega ^ 2) / v
--    let B : ℂ := 2 / v ^ 6 - 16 / v + 4 * rho / v
--    let C : ℂ :=
--    2 / v ^ 3 * ch1SquareRoot (1 / v ^ 6 - 4 * rho / v - 8 / v) -
--    8 * (1 - rho + 2 * v ^ 5) /
--    (v * ch1SquareRoot (1 - 8 * v ^ 5 - 4 * rho * v ^ 5))
--    ch1SquareRoot A1 - ch1SquareRoot A2 = -ch1SquareRoot (B - C)
--   Differs from the printed source only in notation: the book evaluates this radical with its argument convention -pi <= theta < pi (p.51); Lean's principal square root uses (-pi, pi], so the root is written with an explicit minus sign. Not a misprint. Domain interpretation: we assert a positive real epsilon at most 1 and all real q with 0<q<epsilon, rather than a global 0<q<1 principal-root formula. The selected square-root branches follow the book proof near q→0+ (p.46 and p.51/PDF 62). The independent pre-compile audit evaluated the printed positive outer root with the upper-bank convention, obtaining scaled residual 2.0 at q=0.2 and 1.03315799323 at q=0.6; the typed local branch translation had residuals 6.93e-65, 8.32e-69, and 7.22e-70 at q=0.01, 0.1, and 0.2 (at least 64 agreeing decimal digits). Our independent 50-working-digit probes give typed scaled residuals q=0.01: 7.43158592921519e-46 (45 supported decimal digits), q=0.1: 2.23078380399563e-48 (47 supported decimal digits), q=0.2: 2.21869099887299e-51 (50 supported decimal digits); the q=0.6 global principal reading fails, and finite probes do not prove the existential epsilon. The upper-bank comparison is not an evaluation under the book's lower-bank convention and does not establish a misprint.
--
--   **Discrepancy from the printed source.** Differs from the printed source only in notation: the book evaluates this radical with its argument convention -pi <= theta < pi (p.51); Lean's principal square root uses (-pi, pi], so the root is written with an explicit minus sign. Not a misprint. Domain interpretation: we assert a positive real epsilon at most 1 and all real q with 0<q<epsilon, rather than a global 0<q<1 principal-root formula. The selected square-root branches follow the book proof near q→0+ (p.46 and p.51/PDF 62). The independent pre-compile audit evaluated the printed positive outer root with the upper-bank convention, obtaining scaled residual 2.0 at q=0.2 and 1.03315799323 at q=0.6; the typed local branch translation had residuals 6.93e-65, 8.32e-69, and 7.22e-70 at q=0.01, 0.1, and 0.2 (at least 64 agreeing decimal digits). Our independent 50-working-digit probes give typed scaled residuals q=0.01: 7.43158592921519e-46 (45 supported decimal digits), q=0.1: 2.23078380399563e-48 (47 supported decimal digits), q=0.2: 2.21869099887299e-51 (50 supported decimal digits); the q=0.6 global principal reading fails, and finite probes do not prove the existential epsilon. The upper-bank comparison is not an evaluation under the book's lower-bank convention and does not establish a misprint.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.10.1, p. 45, eq. (1.10.11) minus.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem lemma_1_10_1_p06 :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q : ℝ, 0 < q → q < ε →
      let qC : ℂ := q
      let v : ℂ := ch1R (3 * (Real.log q : ℂ))
      let rho : ℂ := eulerF (qC ^ 3) ^ 2 / (qC * eulerF (qC ^ 15) ^ 2)
      let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
      let A1 : ℂ := 1 / v ^ 6 - (8 + 4 * rho * omega) / v
      let A2 : ℂ := 1 / v ^ 6 - (8 + 4 * rho * omega ^ 2) / v
      let B : ℂ := 2 / v ^ 6 - 16 / v + 4 * rho / v
      let C : ℂ :=
        2 / v ^ 3 * ch1SquareRoot (1 / v ^ 6 - 4 * rho / v - 8 / v) -
          8 * (1 - rho + 2 * v ^ 5) /
            (v * ch1SquareRoot (1 - 8 * v ^ 5 - 4 * rho * v ^ 5))
      ch1SquareRoot A1 - ch1SquareRoot A2 = -ch1SquareRoot (B - C) := by sorry
end RamanujanLostNotebook.PartI
