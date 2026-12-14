-- Prove2me | Theorems.hex_e5.hex_a8.Thm_LocalLindbladLearn_lemma_3_2
-- name    : LocalLindbladLearn.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:47.532817+00:00
-- url     : https://prove2.me/theorems/e5a8cc30-e90a-59e8-b447-1365dc8ea33c
-- title:
--   Interpolation error $|L_{vw}-p'_q(0)|\le\varepsilon/2$
-- statement:
--   Let $\mathcal L$ be a $k$-local Lindbladian on $n$ qubits with local dynamical strength $\lambda_{\mathrm{loc}}\le\Lambda$, and let $0<\varepsilon<k\Lambda$ (the standing assumption of Section 3). Set
--   $$T=\frac{1}{2k\Lambda},\qquad q=\lceil\log_2(2k\Lambda/\varepsilon)\rceil,\qquad t_j=\frac T2\Big(1-\cos\frac{j\pi}{q}\Big),\ j=0,\dots,q,$$
--   and let $p_q$ be the polynomial of degree at most $q$ interpolating $t\mapsto R_{vw}(t)$ at the nodes $t_j$, so that $p'_q(0)=\sum_{j=0}^q\ell'_j(0)R_{vw}(t_j)$ with the Lagrange basis polynomials $\ell_j$. Then for every $(v,w)\in\mathcal T_k$,
--   $$|L_{vw}-p'_q(0)|\le\frac\varepsilon2 .$$
--
--   This is the bias of the endpoint-differentiation step of Algorithm 1.
--
--   Differences from the source:
--   - reading: Section 3 standing assumption $\varepsilon<k\Lambda$ (p. 18) → hypothesis `ε < k * Λ`; reason: stated once at the top of Section 3; it makes $q\ge1$
--   - encoding: an $n$-qubit, $k$-local Lindbladian (with $n,k\ge1$ implicit) → hypotheses `1 ≤ n`, `1 ≤ k`; reason: nondegeneracy: excludes only the empty system and the Lindbladian with no terms
--   - encoding: PTM entries $R_{vw}(t)$, $L_{vw}$ (real) → real parts of $2^{-n}\operatorname{tr}(\cdot)$; reason: the traces are real for a Lindbladian; same values
--   - encoding: $p'_q(0)$ of the interpolating polynomial → the published endpoint rule $\sum_{j=0}^q\ell'_j(0)R_{vw}(t_j)$ (`endpointRule`); reason: the paper's own identity (p. 19) for the derivative of the interpolant
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Lemma 3.2, p. 19 (PDF 21)

import Mathlib
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
import Definitions.hex_2a.hex_29.Def_LocalLindbladLearn_Algorithm1
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_53.hex_d9.Def_ArbLindbladLearn_Supplement_LocalStrengthLE

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Lemma 3.2 (Interpolation error, p. 19, PDF 21), arXiv:2606.20535v3: with `T = 1/(2kΛ)` and
`q = ⌈log₂(2kΛ/ε)⌉`, the derivative at `0` of the degree-`q` interpolant of `t ↦ R_vw(t)` at the
Chebyshev–Lobatto nodes, `p'_q(0) = Σ_{j=0}^q ℓ'_j(0) R_vw(t_j)`, satisfies
`|L_vw − p'_q(0)| ≤ ε/2` for every `(v, w) ∈ 𝒯_k` (standing assumption `ε < kΛ` of Section 3). -/
theorem lemma_3_2 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (Λ ε : ℝ) (hΛ : 0 < Λ)
    (hε : 0 < ε) (hεk : ε < k * Λ) (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (hloc : IsKLocal k c) (hstr : LocalStrengthLE c Λ) (v w : Pauli n) (hvw : (v, w) ∈ Tk n k) :
    |ptmL c v w - endpointRule (alg1q k Λ ε) (alg1T k Λ) (fun t => ptmR c t v w)| ≤ ε / 2 := by sorry

end LocalLindbladLearn
