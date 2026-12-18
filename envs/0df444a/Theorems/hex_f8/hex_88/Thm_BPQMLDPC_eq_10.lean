-- Prove2me | Theorems.hex_f8.hex_88.Thm_BPQMLDPC_eq_10
-- name    : BPQMLDPC.eq_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:17.830844+00:00
-- url     : https://prove2.me/theorems/f8882ad4-ed58-5e45-88b4-3b978aa85521
-- title:
--   Eq. (10) — the canonical PGM has the same conditional error for every input symbol
-- statement:
--   Let $q$ be prime and $W_H$ a heralded mixture in canonical form with component eigen lists $\lambda_x$ and weights $p_x$. For every input $j\in[q]$,
--   $$1-\operatorname{Tr}[(\Pi_j\otimes I)W_H(j)]=\sum_xp_x\Big(1-\Big(\frac1q\sum_m\sqrt{\lambda_{x,m}}\Big)^2\Big)=P_{\rm err}(W_H).$$
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: Perr(W) of a heralded mixture / tree channel → `optErr`, 1 − the supremum over all POVMs of the uniform-prior success probability; reason: Lemma 18 identifies the paper's Perr with the optimal error, attained by the PGM
--   - encoding: W_H in canonical form → `canonHerald p λ` with p a probability vector and admissible λ_x; reason: Definition 17 with Eq. (2)
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Eq. (10), p. 13

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Eq. (10), p. 13: for a heralded mixture `W_H` in canonical form with
component eigen lists `λ_x`, the PGM `{Π_j ⊗ I}` has the same conditional error probability for
every input symbol `j`:
`1 − Tr[(Π_j ⊗ I) W_H(j)] = Σ_x p_x (1 − ((1/q) Σ_m √λ_{x,m})²) = Perr(W_H)`. -/
theorem eq_10 {q : ℕ} [NeZero q] (hq : q.Prime) {X : Type} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (lam : X → ZMod q → ℝ) (hp : IsProbVec p) (hlam : ∀ x, IsEigenListVec (lam x))
    (j : ZMod q) :
    1 - (pgmHerald q X j * canonHerald p lam j).trace.re =
        ∑ x, p x * (1 - ((1 / (q : ℝ)) * ∑ m : ZMod q, Real.sqrt (lam x m)) ^ 2) ∧
      1 - (pgmHerald q X j * canonHerald p lam j).trace.re = optErr (canonHerald p lam) := by sorry

end BPQMLDPC
