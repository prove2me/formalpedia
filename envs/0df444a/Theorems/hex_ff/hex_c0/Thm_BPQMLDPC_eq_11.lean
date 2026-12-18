-- Prove2me | Theorems.hex_ff.hex_c0.Thm_BPQMLDPC_eq_11
-- name    : BPQMLDPC.eq_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:48.324481+00:00
-- url     : https://prove2.me/theorems/ffc0ad7a-a776-5c56-897f-0f4b95d322ed
-- title:
--   Eq. (11) — $W_t^{a}\in M_q$, $F^2/4\le P_{\rm err}\le(q-1)F$ pointwise and on average; the two success conditions are equivalent
-- statement:
--   Let $q$ be prime, $d_v,d_c\ge2$, and $W$ a symmetric $q$-ary PSC. On the $(d_v,d_c)$-regular computation tree, for every $t$ and every coefficient trajectory $a\in A_t$, the tree channel $W_t^{a}$ belongs to $M_q$ and
--   $$\frac{F(W_t^a)^2}{4}\le P_{\rm err}(W_t^a)\le(q-1)F(W_t^a);$$
--   averaging, $F_t^2/4\le P_t\le(q-1)F_t$ for every $t$; consequently $F_t(W)\to0$ if and only if $P_t(W)\to0$.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: Perr(W) of a heralded mixture / tree channel → `optErr`, 1 − the supremum over all POVMs of the uniform-prior success probability; reason: Lemma 18 identifies the paper's Perr with the optimal error, attained by the PGM
--   - generalization: (d_v, d_c)-regular tree under the standing assumption 2 ≤ d_v < d_c → every d_v ≥ 2 and d_c ≥ 2; reason: the result concerns the computation tree only and its argument (Theorem 19, Lemma 18, Jensen) does not use d_v < d_c; every source instance satisfies the Lean hypotheses
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Eq. (11), p. 18

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Eq. (11), p. 18: on the `(d_v, d_c)`-regular computation tree with physical
symmetric PSC `W`, for every coefficient trajectory `a_t ∈ A_t`, `W_t^{a_t} ∈ M_q` and
`F(W_t^{a_t})²/4 ≤ Perr(W_t^{a_t}) ≤ (q − 1)F(W_t^{a_t})`; averaging, `F_t²/4 ≤ P_t ≤ (q − 1)F_t`;
hence the two convergence conditions defining `Reg_BPQM(d_v, d_c)` are equivalent. -/
theorem eq_11 {q : ℕ} [NeZero q] (hq : q.Prime) {dv dc : ℕ} (hdv : 2 ≤ dv) (hdc : 2 ≤ dc)
    {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) :
    (∀ (t : ℕ) (a : RegTraj q dv dc t),
      InMq (treeChan (pureChan ψ) t (constTree dv dc t) a) ∧
        chanFid (treeChan (pureChan ψ) t (constTree dv dc t) a) ^ 2 / 4 ≤
          optErr (treeChan (pureChan ψ) t (constTree dv dc t) a) ∧
        optErr (treeChan (pureChan ψ) t (constTree dv dc t) a) ≤
          ((q : ℝ) - 1) * chanFid (treeChan (pureChan ψ) t (constTree dv dc t) a)) ∧
    (∀ t : ℕ, regFid dv dc ψ t ^ 2 / 4 ≤ regErr dv dc ψ t ∧
      regErr dv dc ψ t ≤ ((q : ℝ) - 1) * regFid dv dc ψ t) ∧
    (Tendsto (regFid dv dc ψ) atTop (𝓝 0) ↔ Tendsto (regErr dv dc ψ) atTop (𝓝 0)) := by sorry

end BPQMLDPC
