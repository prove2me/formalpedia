-- Prove2me | Theorems.hex_ee.hex_38.Thm_BPQMLDPC_lemma_21
-- name    : BPQMLDPC.lemma_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:54.285471+00:00
-- url     : https://prove2.me/theorems/ee38aaaa-fbf1-5f0b-b496-edce46240e80
-- title:
--   Lemma 21 — covariance of the depth-$\ell$ BPQM success projectors under local codeword shifts (Eq. (16))
-- statement:
--   Let $q$ be prime, $2\le d_v<d_c$, and fix a realized $(d_v,d_c)$-regular Tanner multigraph with nonzero edge coefficients, a depth $\ell$, outgoing edges $e_i$, and the canonical PSC with an admissible eigen list $\lambda$. Let $i\in G_\ell$, $J_i$ the variable nodes of $N_\ell(i)$, $U_{\ell,i}$ the depth-$\ell$ BPQM circuit and $\Pi_i(c)=U_{\ell,i}^\dagger(\Pi_c\otimes I)U_{\ell,i}$ (Eq. (15)). If $c$ and $c'$ both satisfy every parity check whose check node lies in $N_\ell(i)$, and $d_j=c'_j-c_j$, then
--   $$\Big(\bigotimes_{j\in J_i}U_{d_j}^\dagger\Big)\,\Pi_i(c'_i)\,\Big(\bigotimes_{j\in J_i}U_{d_j}\Big)=\Pi_i(c_i)\qquad(16),$$
--   all operators acting as the identity on the qudits outside $J_i$.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: random (d_v, d_c)-regular ensemble → uniform average over socket bijections `(Σ _ : Fin N, Fin d_v) ≃ (Σ _ : Fin (N d_v / d_c), Fin d_c)` and independent uniform unit coefficients per edge; reason: the socket construction of p. 19
--   - encoding: c_{J_i}, c'_{J_i} ∈ F_q^{J_i} satisfying the checks of N_ℓ(i) → c, c' : Fin N → ZMod q satisfying Σ_j H_{s,j} c_j = 0 for every check s of N_ℓ(i); reason: every variable of a check of N_ℓ(i) lies in J_i, so only c_{J_i} matters
--   - encoding: U_{ℓ,i}, the depth-ℓ BPQM unitary → `bpqmU λ ℓ (degTree …) (trajOf …)`, the concrete Section 3.3 circuit on the qudits of J_i; reason: the circuit is specified on pp. 11-16; the operators act as the identity outside J_i as the lemma states
--   - encoding: the BPQM circuit and channel outputs of a symmetric q-ary PSC W → the circuit `bpqm λ` and the canonical states `canonState λ` of an admissible eigen list λ (λ_j ≥ 0, Σ λ_j = q); reason: Section 3.3 specifies every node unitary through eigen lists (pp. 14-15) and the decoder acts on canonical outputs; every symmetric PSC is isometrically equivalent to the canonical PSC of its eigen list (Lemma 7 of [18], p. 6)
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 21, p. 20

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

open Classical in
/-- arXiv:2609.05857v2, Lemma 21, pp. 20–21: let `i ∈ G_ℓ`, `J_i` the variable nodes of `N_ℓ(i)`,
`U_{ℓ,i}` the depth-`ℓ` BPQM unitary and `Π_i(c) = U_{ℓ,i}†(Π_c ⊗ I)U_{ℓ,i}` (Eq. (15)). If
`c_{J_i}, c'_{J_i}` both satisfy every parity check whose check node belongs to `N_ℓ(i)` and
`d_j = c'_j − c_j`, then `(⊗_{j∈J_i} U_{d_j}†) Π_i(c'_i) (⊗_{j∈J_i} U_{d_j}) = Π_i(c_i)` (Eq. (16)), all
operators acting as the identity on the channel-output qudits outside `J_i`. Stated for a realized
`(d_v, d_c)`-regular Tanner multigraph with nonzero edge coefficients, any depth `ℓ` and any choice
of outgoing edges. -/
theorem lemma_21 {q : ℕ} [NeZero q] (hq : q.Prime) {N dv dc : ℕ} (hdv : 2 ≤ dv) (hdc : dv < dc)
    (lam : ZMod q → ℝ) (hlam : IsEigenListVec lam) (σ : RegSample N dv dc) (a : RegCoef q N dv)
    (ℓ : ℕ) (out : Fin N → Fin dv) (i : Fin N) (hi : i ∈ goodSet (regTanner σ) ℓ out)
    (c c' : Fin N → ZMod q)
    (hc : ∀ p : CPosD ℓ (degTree (regTanner σ) ℓ ⟨i, out i⟩),
      ∑ j, pcm (regTanner σ) a (checkAt (regTanner σ) ℓ ⟨i, out i⟩ p) j * c j = 0)
    (hc' : ∀ p : CPosD ℓ (degTree (regTanner σ) ℓ ⟨i, out i⟩),
      ∑ j, pcm (regTanner σ) a (checkAt (regTanner σ) ℓ ⟨i, out i⟩ p) j * c' j = 0) :
    (piKron fun j => if j ∈ Set.range (varAt (regTanner σ) ℓ ⟨i, out i⟩)
        then shiftU q (c' j - c j) else 1)ᴴ *
      succProj lam (regTanner σ) a ℓ out i (c' i) *
      (piKron fun j => if j ∈ Set.range (varAt (regTanner σ) ℓ ⟨i, out i⟩)
        then shiftU q (c' j - c j) else 1) =
    succProj lam (regTanner σ) a ℓ out i (c i) := by sorry

end BPQMLDPC
