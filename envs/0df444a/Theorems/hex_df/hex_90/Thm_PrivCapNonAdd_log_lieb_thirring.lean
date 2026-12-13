-- Prove2me | Theorems.hex_df.hex_90.Thm_PrivCapNonAdd_log_lieb_thirring
-- name    : PrivCapNonAdd.log_lieb_thirring
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-13T19:03:19.484828+00:00
-- url     : https://prove2.me/theorems/df90de9f-1908-54cd-b9f6-82b30be5875f
-- title:
--   Logarithmic Lieb--Thirring inequality: $\operatorname{Tr}(X\log X) \le \operatorname{Tr}((A\log A)B) + \operatorname{Tr}(AB\log B)$
-- statement:
--   Let $A, B \in M_n(\mathbb{C})$ be finite-dimensional complex Hermitian matrices with $A \ge 0$ (positive semidefinite) and $B > 0$ (positive definite), and let $X = A^{1/2} B A^{1/2} \ge 0$. Then the logarithmic Lieb--Thirring inequality holds:
--   $$\operatorname{Tr}(X \log X) \le \operatorname{Tr}((A \log A) B) + \operatorname{Tr}(A B \log B),$$
--   where $x \log x$ is extended continuously by $0 \log 0 = 0$ on the spectrum of $A$ and $X$. This inequality is obtained by differentiating the Araki--Lieb--Thirring trace inequality $\operatorname{Tr}((A^{1/2} B A^{1/2})^r) \le \operatorname{Tr}(A^r B^r)$ ($r \ge 1$) at $r = 1$ for $A, B > 0$ and passing to the limit $A + \varepsilon I \to A$ as $\varepsilon \downarrow 0$.
-- source:
--   C. King, The capacity of the quantum depolarizing channel, IEEE Trans. Inform. Theory 49 (2003), 221-229, arXiv:quant-ph/0204172, Section IV (derivative at p = 1 of the Lieb-Thirring inequality); H. Araki, On an inequality of Lieb and Thirring, Lett. Math. Phys. 19 (1990), 167-170.

import Mathlib

open Matrix
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- Logarithmic Lieb--Thirring inequality (derivative of Araki--Lieb--Thirring at `r = 1`):
for finite-dimensional complex matrices `A ≥ 0` and `B > 0`, letting `X = √A B √A`,
`Tr(X log X) ≤ Tr((A log A) B) + Tr(A B log B)`. -/
theorem log_lieb_thirring {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosDef)
    (hX : (cfc Real.sqrt A * B * cfc Real.sqrt A).PosSemidef) :
    ∑ i, hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i) ≤
      (Matrix.trace (cfc (fun x : ℝ => x * Real.log x) A * B)).re +
      (Matrix.trace (A * B * cfc Real.log B)).re := by sorry

end PrivCapNonAdd
