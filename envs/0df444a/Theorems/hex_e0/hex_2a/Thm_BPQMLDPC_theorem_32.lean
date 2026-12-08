-- Prove2me | Theorems.hex_e0.hex_2a.Thm_BPQMLDPC_theorem_32
-- name    : BPQMLDPC.theorem_32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:41.08487+00:00
-- url     : https://prove2.me/theorems/e02ad768-5ff0-59a8-ad51-78568efb4b57
-- title:
--   Theorem 32 — double-exponential decay $P_{\gamma,\eta,\ell+s}\le Ae^{-\beta(d_\eta-1)^s}$ on an irregular tree
-- statement:
--   Let $q$ be prime, $\eta,\gamma$ finitely supported degree distributions with $d_\eta=\min\{i:\eta_i>0\}\ge3$, and $W$ a symmetric $q$-ary PSC in $\mathrm{Reg}_{\rm BPQM}(\gamma,\eta)$. There are $A,\beta>0$ and an integer $\ell\ge0$ such that for every $s\ge0$
--   $$\mathbb E_{D_{\ell+s}}\mathbb E_{A_{\ell+s}\mid D_{\ell+s}}\big[P_{\rm err}(W_{\ell+s}(D_{\ell+s},A_{\ell+s}))\big]\le A\exp\big(-\beta(d_\eta-1)^s\big)\qquad(25).$$
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: finite-support degree distributions → finitely supported `ℕ →₀ ℝ`, nonnegative, summing to one, no mass at degree 0 (`IsDegDist`); reason: L(x) = Σ_{i≥1} L_i x^i with L(1) = 1 (p. 31); every edge-perspective η arises from some L
--   - encoding: Perr(W) of a heralded mixture / tree channel → `optErr`, 1 − the supremum over all POVMs of the uniform-prior success probability; reason: Lemma 18 identifies the paper's Perr with the optimal error, attained by the PGM
--   - reading: check nodes of degree j = 1 (allowed: P(x) = Σ_{j≥1} P_j x^j, p. 31) for which the p. 18 check recursion is not defined → the p. 18 formula applied with j = 1, i.e. the operator q·1{c = 0} (fidelity 0, optimal error 0); reason: the paper counts q^{j−2} admissible tuples, which presumes j ≥ 2; applying its formula literally is the only reading available, and when γ_1 = 0 nothing changes
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Theorem 32, p. 33

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Theorem 32 (Double-exponential decay on an irregular tree), p. 33: for a
symmetric q-ary PSC `W`, `d_η = min{i : η_i > 0} ≥ 3` and `W ∈ Reg_BPQM(γ, η)`, there are
`A, β > 0` and an integer `ℓ ≥ 0` with
`E_{D_{ℓ+s}} E_{A_{ℓ+s}|D_{ℓ+s}}[Perr(W_{ℓ+s}(D_{ℓ+s}, A_{ℓ+s}))] ≤ A exp(−β (d_η − 1)^s)` for every
`s ≥ 0` (Eq. (25)). -/
theorem theorem_32 {q : ℕ} [NeZero q] (hq : q.Prime) (η γ : ℕ →₀ ℝ) (hη : IsDegDist η)
    (hγ : IsDegDist γ) {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) (hd : 3 ≤ minDeg η) (hreg : RegBPQMIrr η γ ψ) :
    ∃ A β : ℝ, 0 < A ∧ 0 < β ∧ ∃ ℓ : ℕ, ∀ s : ℕ,
      irrErr η γ ψ (ℓ + s) ≤ A * Real.exp (-β * ((minDeg η : ℝ) - 1) ^ s) := by sorry

end BPQMLDPC
