-- Prove2me | Theorems.hex_f1.hex_5f.Thm_QCapStrongConverse_lemma_11
-- name    : QCapStrongConverse.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:41.22348+00:00
-- url     : https://prove2.me/theorems/f15f49df-f62d-5915-a97c-40e7178eb5b6
-- title:
--   Lemma 11 — conditional matrix powers: $\|(I_A\otimes\rho_B)^{-s/2}\rho_{AB}^{s/2}\|_\infty\le(\dim A)^{s/2}$ and the $\sqrt{2(\dim A-1)}|s|$ bound
-- statement:
--   For any state $\rho_{AB}$ (singular states allowed) and $0<s\le1$,
--   $$\|(I_A\otimes\rho_B)^{-s/2}\rho_{AB}^{s/2}\|_\infty\le(\dim A)^{s/2},\qquad(72)$$
--   and for every $-1\le s\le1$,
--   $$\big\|[(I_A\otimes\rho_B)^{-s/2}\rho_{AB}^{s/2}-I]\sqrt{\rho_{AB}}\big\|_2\le\sqrt{2(\dim A-1)}\,|s|.\qquad(73)$$
--   Negative powers are evaluated on the support and extended by zero; the bounds do not depend on $\dim B$ or on the smallest nonzero eigenvalues.
--
--   Differences from the source:
--   - encoding: matrix powers 'evaluated on the support and extended by zero' → `gpow A t` ($x^t$ on nonzero eigenvalues, $0$ on the kernel, also at $t=0$); reason: the paper's convention; at $s=0$ both sides of (73) are $0$ under either reading of $x^0$
--   - encoding: $\|\cdot\|_\infty$ and $\|\cdot\|_2$ → `opNorm` ($\sup_{\|v\|=1}\|Xv\|$) and `frobNorm` ($\sqrt{\mathrm{Tr}X^\dagger X}$); reason: standard definitions of the operator and Hilbert–Schmidt norms
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Lemma 11, p. 14, Eqs. (72)-(73)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Lemma 11 (Conditional matrix powers).** arXiv:2609.08998v1, Lemma 11, p. 14, Eqs. (72)–(73).
For any state `ρ_AB` (singular allowed): for `0 < s ≤ 1`,
`‖(I_A ⊗ ρ_B)^{−s/2} ρ_AB^{s/2}‖_∞ ≤ (dim A)^{s/2}` (72); and for `−1 ≤ s ≤ 1`,
`‖[(I_A ⊗ ρ_B)^{−s/2} ρ_AB^{s/2} − I] √ρ_AB‖₂ ≤ √(2(dim A − 1)) |s|` (73). Negative powers are
evaluated on the support and extended by zero (`gpow`). -/
theorem lemma_11 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) :
    (∀ s : ℝ, 0 < s → s ≤ 1 →
      opNorm (gpow ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) (-s / 2) * gpow ρ (s / 2))
        ≤ (Fintype.card A : ℝ) ^ (s / 2)) ∧
    (∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      frobNorm ((gpow ((1 : Matrix A A ℂ) ⊗ₖ ptraceLeft ρ) (-s / 2) * gpow ρ (s / 2) - 1) *
          gpow ρ (1 / 2))
        ≤ Real.sqrt (2 * ((Fintype.card A : ℝ) - 1)) * |s|) := by sorry

end QCapStrongConverse
