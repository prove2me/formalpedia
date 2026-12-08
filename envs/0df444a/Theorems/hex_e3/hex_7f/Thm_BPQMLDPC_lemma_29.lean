-- Prove2me | Theorems.hex_e3.hex_7f.Thm_BPQMLDPC_lemma_29
-- name    : BPQMLDPC.lemma_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:20.129391+00:00
-- url     : https://prove2.me/theorems/e37f819b-149b-561e-8c25-0009be910f3e
-- title:
--   Lemma 29 — $|B_\ell|/N\to0$ in probability and $\mathbb P\{|B_\ell|\ge d_{\min}(C_N)\}\to0$
-- statement:
--   Let $q$ be prime, $3\le d_v<d_c$, $\alpha=(d_v-1)(d_c-1)$, and $\ell(N)$ a depth function with $\alpha^{2\ell(N)}=o(N)$. For every choice of outgoing edges, along admissible $N$: for every $\varepsilon>0$, $\mathbb P\{|B_{\ell(N)}|\ge\varepsilon N\}\to0$, and $\mathbb P\{|B_{\ell(N)}|\ge d_{\min}(C_N)\}\to0$.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: random (d_v, d_c)-regular ensemble → uniform average over socket bijections `(Σ _ : Fin N, Fin d_v) ≃ (Σ _ : Fin (N d_v / d_c), Fin d_c)` and independent uniform unit coefficients per edge; reason: the socket construction of p. 19
--   - reading: lim_{N→∞} → limit along the admissible blocklengths {N : d_c ∣ N d_v} (`admFilter`); reason: m = N d_v/d_c check nodes exist only there (p. 19)
--   - generalization: the decoder fixes one outgoing edge e_i per variable node and an (arbitrary) order of G_ℓ → the statement holds for every choice rule `out`, `ord` given as functions of the Tanner graph (socket matching), separately for each N; reason: the paper leaves both choices free ('fix one outgoing edge', 'an arbitrary ordering', pp. 20, 29); each fixed choice is an instance
--   - encoding: |B_ℓ|/N → 0 in probability → ∀ ε > 0, P{ε N ≤ |B_ℓ|} → 0; reason: definition of convergence in probability for nonnegative |B_ℓ|/N
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 29, p. 28

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
import Definitions.hex_e2.hex_a0.Def_BPQMLDPC_Circuit
import Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder
import Definitions.hex_41.hex_90.Def_BPQMLDPC_Ensembles

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Lemma 29, p. 28: for the `(d_v, d_c)`-regular ensemble with `d_v ≥ 3` and a
depth function with `α^{2ℓ(N)} = o(N)`: `|B_ℓ|/N → 0` in probability, and
`P{|B_ℓ| ≥ d_min(C_N)} → 0` (limits along admissible `N`, probabilities over the socket matching and
the coefficients, any choice of outgoing edges). -/
theorem lemma_29 {q : ℕ} [NeZero q] (hq : q.Prime) {dv dc : ℕ} (hdv : 3 ≤ dv) (hdc : dv < dc)
    (ℓ : ℕ → ℕ)
    (hℓ : (fun N : ℕ => (((dv : ℝ) - 1) * ((dc : ℝ) - 1)) ^ (2 * ℓ N)) =o[atTop]
      (fun N : ℕ => (N : ℝ)))
    (out : (N : ℕ) → RegSample N dv dc → Fin N → Fin dv) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun N => regProb (q := q) (fun σ _ =>
        ε * N ≤ ((badSet (regTanner σ) (ℓ N) (out N σ)).card : ℝ))) (admFilter dv dc) (𝓝 0)) ∧
    Tendsto (fun N => regProb (q := q) (fun σ a =>
        dmin (codeOf (pcm (regTanner σ) a)) ≤
          (((badSet (regTanner σ) (ℓ N) (out N σ)).card : ℕ) : ℕ∞))) (admFilter dv dc) (𝓝 0) := by sorry

end BPQMLDPC
