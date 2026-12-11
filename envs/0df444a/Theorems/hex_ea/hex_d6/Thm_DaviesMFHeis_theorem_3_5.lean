-- Prove2me | Theorems.hex_ea.hex_d6.Thm_DaviesMFHeis_theorem_3_5
-- name    : DaviesMFHeis.theorem_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:26.793576+00:00
-- url     : https://prove2.me/theorems/ead6f41d-bbf7-5782-86e8-1322754ce709
-- title:
--   Theorem 3.5 — $-\mathcal L_{\rm loc}\ge\Omega(1)$ on $\mathrm{comm}(S_n)^{\perp_\rho}$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Theorem 3.5 ($\mathcal L_{\rm loc}$ lower bound on $\mathrm{comm}(S_n)^{\perp_\rho}$).** For every $\beta\ge0$ there is $c>0$ such that for every $n\ge1$ and every $X\in\mathrm{comm}(S_n)^{\perp_\rho}$,
--
--   $$\langle X,-\mathcal L_{\rm loc}(X)\rangle_\rho\ \ge\ c\,\|X\|_\rho^2 .$$
--
--   The constant depends on $\beta$ (the paper suppresses this dependence) but not on $n$.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - reading: Θ(·)/Ω(·)/O(·) as functions of n at fixed β → constants chosen after β (depending on β only) and before n, valid for every n ≥ 1; reason: the paper's convention (p. 3; footnote 10, p. 14); each gap is positive and finite for fixed n, so a bound for large n extends to all n by adjusting the constant
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Theorem 3.5, p. 12

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Theorem 3.5** (p. 12). For every `β ≥ 0` there is `c > 0` such that for all `n ≥ 1` and
`X ∈ comm(S_n)^{⊥ρ}`, `⟨X, −L_loc(X)⟩_ρ ≥ c ‖X‖²_ρ`. -/
theorem theorem_3_5 (β : ℝ) (hβ : 0 ≤ β) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ X ∈ kmsPerp β (commSn n),
      c * kmsNormSq β X ≤ dirichlet β (Lloc β n) X := by sorry

end DaviesMFHeis
