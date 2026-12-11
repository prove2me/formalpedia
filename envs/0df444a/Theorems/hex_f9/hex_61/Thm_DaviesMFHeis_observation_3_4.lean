-- Prove2me | Theorems.hex_f9.hex_61.Thm_DaviesMFHeis_observation_3_4
-- name    : DaviesMFHeis.observation_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:25.896484+00:00
-- url     : https://prove2.me/theorems/f9615991-ab36-5098-ae84-a2c6b69010e2
-- title:
--   Observation 3.4 — each $\mathcal A^{(\ell)}$ is $\mathcal L_{\rm loc}$-invariant and the gap on $\mathrm{comm}(S_n)$ is the minimum over the sectors (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Observation 3.4 ($\mathcal L_{\rm loc}$ respects the decomposition of $\mathrm{comm}(S_n)$).** For $\beta\ge0$, $n\ge1$: every $\mathcal A^{(\ell)}$, $\ell\ge0$, is invariant under $\mathcal L_{\rm loc}$, and
--
--   $$\mathrm{gap}\big(\mathcal L_{\rm loc}|_{\mathrm{comm}(S_n)}\big)=\min\Big\{\mathrm{gap}\big(\mathcal L_{\rm loc}|_{\mathcal A^{(0)}}\big),\ \min_{1\le \ell\le n}\min\mathrm{spec}\big(-\mathcal L_{\rm loc}|_{\mathcal A^{(\ell)}}\big)\Big\}.$$
--
--   Here $\mathcal A^{(\ell)}$ is the spin-$\ell$ isotypic component of $\mathrm{comm}(S_n)$ under $SU(2)$.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: A^(ℓ) = spin-ℓ isotypic component of comm(S_n) (Eq. (3.14)) → A^(ℓ) = comm(S_n) ∩ ker(−2L_{su(2)} − ℓ(ℓ+1)); A^(ℓ,q) adds the q-eigenspace of ad_{S^Z_tot}; reason: the Casimir −2L_{su(2)} acts as ℓ(ℓ+1) exactly on the spin-ℓ component ((A.18)–(A.21), p. 30), and ℓ ↦ ℓ(ℓ+1) is injective on ℕ
--   - encoding: min over ℓ ≥ 1 → min over 1 ≤ ℓ ≤ n; reason: comm(S_n) = A^(0) ⊕ … ⊕ A^(n) (Eq. (3.14)); A^(ℓ) = 0 for ℓ > n
--   - encoding: gap = smallest nonzero eigenvalue of −L (p. 6) → gap valued in EReal: the infimum of −Re μ over the nonzero eigenvalues μ of L (⊤ if there is none); reason: the eigenvalues of the KMS self-adjoint generators are real, so −Re μ is the eigenvalue of −L; EReal only fixes the value on an empty set
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Observation 3.4, p. 11

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Observation 3.4** (p. 11). Every `A^(ℓ)` is invariant under `L_loc`, and
`gap(L_loc|_{comm(S_n)}) = min{gap(L_loc|_{A^(0)}), min_{ℓ ≥ 1} min spec(−L_loc|_{A^(ℓ)})}`. -/
theorem observation_3_4 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    (∀ ℓ : ℕ, ∀ X ∈ Asec n ℓ, Lloc β n X ∈ Asec n ℓ) ∧
    gapOn (Lloc β n) (commSn n) =
      min (gapOn (Lloc β n) (Asec n 0))
        (⨅ ℓ ∈ Finset.Icc 1 n, minSpecOn (Lloc β n) (Asec n ℓ)) := by sorry

end DaviesMFHeis
