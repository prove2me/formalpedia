-- Prove2me | Theorems.hex_f8.hex_12.Thm_GeneralQPA_lemma_S4_21
-- name    : GeneralQPA.lemma_S4_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:51.528242+00:00
-- url     : https://prove2.me/theorems/f812410f-3280-5115-8fd2-40bfef48adb1
-- title:
--   Lemma S4.21 — $\ln y!=y\ln y-y+O(\ln(y+1))$ with an absolute constant
-- statement:
--   Let $g:\mathbb R_{\ge0}\to\mathbb R$, $g(0)=0$ and $g(x)=x\ln x$ for $x>0$. Then for all integers $y\ge0$,
--
--   $$\ln(y!)=g(y)-y+O(\ln(y+1)),$$
--
--   with an absolute implicit constant. This global Stirling bound gives the exponential rates of multinomial coefficients in Lemma S4.22.
--
--   Differences from the source:
--   - encoding: y = y(n) with an O^{(n)}-bound and absolute constant → ∃ K ∀ y ∈ ℕ; reason: the bound is uniform in y
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.21, p. 32 (PDF 48)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.21 (Global logarithmic Stirling bound), PDF 48. With `g(x) = x ln x` (`g(0) = 0`),
`ln(y!) = g(y) − y + O(ln(y + 1))` for all `y ∈ ℤ_{≥0}`, with an absolute constant (Eq. (S190)). -/
theorem lemma_S4_21 :
    ∃ K : ℝ, ∀ y : ℕ,
      |Real.log (Nat.factorial y : ℝ) - (gEnt y - y)| ≤ K * Real.log ((y : ℝ) + 1) := by sorry

end GeneralQPA
