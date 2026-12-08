-- Prove2me | Theorems.hex_f2.hex_7a.Thm_UncloneableBit_lemma_10
-- name    : UncloneableBit.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:32.771151+00:00
-- url     : https://prove2.me/theorems/f27ac09b-c9a5-5df4-a8c8-e5c920f6ccef
-- title:
--   Lemma 10: Haar measure of the annulus $r<\|U-I\|_f<R$ is $\le Kd^{11/12}e^{-d^2/4}(R-r+\frac{\pi^2}{16}\sqrt d(R^2+r^2))$
-- statement:
--   There is a universal constant $K$ such that for every $d\ge1$ and all $R>r>0$ with $R+\frac{\pi^2}{16}\sqrt dR^2\le1$, the annulus $\mathcal A=\{U\in\mathcal U(d):r<\|U-I\|_f<R\}$ (inner radius $r$, outer radius $R$) has Haar measure $\mu_{\mathcal U(d)}(\mathcal A)\le Kd^{11/12}e^{-d^2/4}\big(R-r+\frac{\pi^2}{16}\sqrt d(R^2+r^2)\big)$.
--
--   Differences from the source:
--   - reading: 'the annulus of inner radius R and outer radius R' → inner radius r, outer radius R; reason: the displayed set {r < ∥U − I∥_f < R} fixes the radii; the second R is a typo for r and changes nothing in the formula
--   - reading: K a universal constant → ∃ K before ∀ d r R; reason: universal = independent of d, r, R
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Lemma 10, p. 10

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

namespace UncloneableBit

/-- Lemma 10, arXiv:2603.08916v2, p. 10: there is a universal constant `K` such that for every
`d` and all `R > r > 0` with `R + (π²/16)√d R² ≤ 1`, the annulus
`A = {U ∈ U(d) : r < ‖U − I‖_f < R}` of inner radius `r` and outer radius `R` has Haar measure
`µ_{U(d)}(A) ≤ K d^{11/12} e^{−d²/4} (R − r + (π²/16)√d (R² + r²))`. -/
theorem lemma_10 :
    ∃ K : ℝ, ∀ (d : ℕ), 1 ≤ d → ∀ r R : ℝ, 0 < r → r < R →
      R + Real.pi ^ 2 / 16 * Real.sqrt d * R ^ 2 ≤ 1 →
      (haarU (Fin d) {U | r < frobN ((U : Matrix (Fin d) (Fin d) ℂ) - 1) ∧
          frobN ((U : Matrix (Fin d) (Fin d) ℂ) - 1) < R}).toReal ≤
        K * (d : ℝ) ^ (11 / 12 : ℝ) * Real.exp (-((d : ℝ) ^ 2 / 4)) *
          (R - r + Real.pi ^ 2 / 16 * Real.sqrt d * (R ^ 2 + r ^ 2)) := by sorry

end UncloneableBit
