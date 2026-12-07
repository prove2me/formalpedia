-- Prove2me | Theorems.hex_f7.hex_cd.Thm_QIPCPQMA_corollary_5_7
-- name    : QIPCPQMA.corollary_5_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:41.68206+00:00
-- url     : https://prove2.me/theorems/f7cdcb8b-ebfd-58e2-800d-601649d20c4c
-- title:
--   Corollary 5.7 — $\mathcal{DLH}(\mathrm{poly}(n),2^{-p(n)},c_{\mathrm{LH}})$ is QMA-complete
-- statement:
--   There exist a polynomial $p$, a constant $c_{\mathrm{LH}}>0$ and a polynomial locality bound $k(n)$ such that
--
--   $$\mathcal{DLH}\big(k(n),\ 2^{-p(n)},\ c_{\mathrm{LH}}\big)$$
--
--   is QMA-complete: yes-instances are $k(n)$-local dual-basis projector Hamiltonians on $n$ qubits with $\lambda_{\min}\le 2^{-p(n)}$, no-instances those with $\lambda_{\min}\ge c_{\mathrm{LH}}$.
--
--   This constant-gap problem is the one the protocol of Section 10 verifies, which yields Theorem 10.3.
--
--   Differences from the source:
--   - reading: n in S_yes(n), S_no(n), a(n), b(n) and k(n); instances of the promise problem → n = number of qubits of H; an instance is a binary string encoding n and the terms (basis, list of qubits, NAND circuit for f); reason: Definition 5.3 indexes by H ∈ C^{2^n}; the Section 5 preamble says terms are efficiently computable, not necessarily local
--   - reading: poly(n) locality → some polynomial k(n); reason: DLH(poly(n), …) names a polynomial locality bound; any k(n) ≥ n imposes no restriction
--   - reading: a, b non-decreasing (Definition 5.3) → no monotonicity requirement on a, b; reason: 2^{−p(n)} is decreasing for non-constant p, so the result's own parameters violate it; it plays no role in the yes- and no-sets
--   - encoding: m = poly(n) terms → any positive number of terms, listed in the instance string; reason: the number of terms is at most the instance length; polynomial-time reductions output polynomial-length instances
--   - encoding: λ_min(H) ≤ a(n), λ_min(H) ≥ b(n) → some unit vector has energy ⟨ψ|H|ψ⟩ ≤ a(n); every unit vector has energy ≥ b(n); reason: equivalent for Hermitian H (the minimum over the unit sphere is attained)
--   - encoding: QMA-complete → membership in the published QMAPerfectCompleteness.Main.QMA and hardness under the published polynomial-time promise reductions PromiseReduces; the proof term of a(n) < b(n) is part of the existential; reason: the standard notion; a(n) < b(n) makes the yes- and no-sets disjoint
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 23, PDF 26, Corollary 5.7

import Definitions.hex_21.hex_4f.Def_QIPCPQMA_DLH

namespace QIPCPQMA

/-- arXiv:2606.09588v1, Corollary 5.7 (p. 23, PDF 26). There exist a polynomial `p`, a constant
`c_LH > 0` and a polynomial locality bound `k` such that `DLH(k(n), 2^{-p(n)}, c_LH)` is
QMA-complete. The proof term `hpc` records `2^{-p(n)} < c_LH`. -/
theorem corollary_5_7 :
    ∃ (k p : Polynomial ℕ) (cLH : ℝ) (_ : 0 < cLH) (hpc : ∀ n, (1 : ℝ) / 2 ^ (p.eval n) < cLH),
      QMAComplete (DLH (fun n => k.eval n) (fun n => 1 / 2 ^ (p.eval n)) (fun _ => cLH) hpc) := by sorry

end QIPCPQMA
