-- Prove2me | Theorems.hex_f5.hex_9c.Thm_BosonAntiConc_theorem_5
-- name    : BosonAntiConc.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:48.430937+00:00
-- url     : https://prove2.me/theorems/f59cacfa-83f8-5c60-bdfd-b92e75a39b65
-- title:
--   Theorem 5 — Hilbert–Schmidt norms of the irreducible components (corrected: one summation index)
-- statement:
--   Let $m\ge2$ and let $O\in W_n$ be an observable (Hermitian). For $0\le l\le n$ let
--   $$g_l(O)=\mathrm{Tr}\Big[\big(L_{l+1\to n}(O)\big)^2\Big].$$
--   Then for every $0\le j\le n$ the component $O_j^{(n)}$ of $O$ on $\lambda_j^{(n)}$ satisfies
--   $$\mathrm{Tr}\Big[\big(O_j^{(n)}\big)^2\Big]=\frac{1}{\alpha_{j,j+1,n}}\sum_{l=0}^{j}\frac{(-1)^{j-l}}{(j-l)!\,(j+l+m-1)_{j-l}}\,g_l(O),\qquad \alpha_{j,j+1,n}=\frac{(n-j)!\,(m+n+j-1)!}{(m+2j-1)!},$$
--   with $(x)_p=x(x+1)\cdots(x+p-1)$. For Hermitian $O$ the left-hand side is the squared Hilbert–Schmidt norm $\|O_j^{(n)}\|_2^2$.
--
--   Together with Lemma 4 this evaluates the projections of Fock projectors that appear in the second moment of output probabilities.
--
--   **Formalization Note** Both sides are complex numbers; the traces are those of the matrices in the Fock basis.
--
--   Differences from the source:
--   - correction: Tr[(O_j^(n))²] = α_{j,j+1,n}^{−1} Σ_{l=0}^{k} (−1)^{k−l}/((k−l)!(k+l+m−1)_{k−l}) g_l with k free on the right → the same sum with k replaced by j; reason: index typo: the left side is indexed by j; the main-text Corollary 1 (Eq. (37)) and the proof (C87)–(C88) use one index
--   - encoding: m modes (the decomposition of [23] and d_k^(n) need m ≥ 2) → hypothesis 2 ≤ m; reason: d_k^(n) is undefined at m = 1 and λ_k^(n) is named through it
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section C 3, Theorem 5, p. 33 (Eqs. (C33)–(C34)); proof (C35)–(C88)

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Theorem 5** (irrep norms; arXiv:2604.14323v1, Theorem 5, p. 33). Let `m ≥ 2`, let `O ∈ W_n`
be an observable (Hermitian), and for `0 ≤ l ≤ n` let `g_l(O) = Tr[(L_{l+1→n}(O))²]`. For every
`0 ≤ j ≤ n`, the component `O_j^(n)` of `O` on `λ_j^(n)` satisfies
`Tr[(O_j^(n))²] = (1/α_{j,j+1,n}) Σ_{l=0}^{j} (−1)^{j−l} g_l / ((j−l)! (j+l+m−1)_{j−l})` with
`α_{j,j+1,n} = (n−j)!(m+n+j−1)!/(m+2j−1)!`. (For Hermitian `O` the left side is the squared
Hilbert–Schmidt norm of `O_j^(n)`.) -/
theorem theorem_5 (m n j : ℕ) (hm : 2 ≤ m) (hj : j ≤ n) (O : Op m n) (hO : O.IsHermitian) :
    ((proj m n j O) ^ 2).trace =
      ((alpha m n j j : ℝ) : ℂ)⁻¹ *
        ∑ l ∈ Finset.range (j + 1),
          ((((-1 : ℝ) ^ (j - l)) /
            (((j - l).factorial : ℝ) * poch ((j : ℝ) + l + m - 1) (j - l)) : ℝ) : ℂ) *
            gk m n l O := by sorry

end BosonAntiConc
