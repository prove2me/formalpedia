-- Prove2me | Theorems.hex_f5.hex_60.Thm_DaviesMFHeis_proposition_F_7
-- name    : DaviesMFHeis.proposition_F_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:08.18126+00:00
-- url     : https://prove2.me/theorems/f560587e-a561-5864-bb40-085fb8f25cfa
-- title:
--   Proposition F.7 — the minimal Rayleigh quotient on $\mathcal A^{(\ell,q)}$ increases in $\ell\ge1$ and does not depend on $q$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Proposition F.7 (Proposition 3.19, restated).** For $\beta\ge0$, $n\ge1$ and $\ell\ge1$, let $R(O)=\langle O,-\mathcal L_{\rm loc}(O)\rangle_\rho/\|O\|_\rho^2$. Then
--
--   $$\min_{O\in\mathcal A^{(\ell+1,q)},\,O\ne0}R(O)\ \ge\ \min_{O\in\mathcal A^{(\ell,q')},\,O\ne0}R(O)\qquad(|q|\le\ell+1,\ |q'|\le\ell),$$
--
--   and $\min_{O\in\mathcal A^{(\ell,q)},O\ne0}R(O)$ is the same for every $|q|\le\ell$.
--
--   **Formalization Note** The minimum over the zero space ($\ell+1>n$) is $+\infty$.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: A^(ℓ) = spin-ℓ isotypic component of comm(S_n) (Eq. (3.14)) → A^(ℓ) = comm(S_n) ∩ ker(−2L_{su(2)} − ℓ(ℓ+1)); A^(ℓ,q) adds the q-eigenspace of ad_{S^Z_tot}; reason: the Casimir −2L_{su(2)} acts as ℓ(ℓ+1) exactly on the spin-ℓ component ((A.18)–(A.21), p. 30), and ℓ ↦ ℓ(ℓ+1) is injective on ℕ
--   - encoding: min over O ∈ A^(ℓ,q), O ≠ 0 → EReal infimum, ⊤ for the zero space; reason: A^(ℓ+1,q) = 0 when ℓ + 1 > n, where the printed minimum is over an empty set
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition F.7, p. 55

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition F.7** (p. 55). The minimum of the Rayleigh quotient `⟨O, −L_loc(O)⟩_ρ / ‖O‖²_ρ` on
`A^(ℓ,q)` is monotonically increasing in `ℓ ≥ 1` and independent of `q`:
`min_{A^(ℓ+1,q)} ≥ min_{A^(ℓ,q')}` for all valid `q, q'`, and the minimum over `A^(ℓ,q)` is the same
for every valid `q`. -/
theorem proposition_F_7 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (∀ q q' : ℤ, |q| ≤ ℓ + 1 → |q'| ≤ ℓ →
      rayleighInf β (Lloc β n) (Asec2 n ℓ q') ≤ rayleighInf β (Lloc β n) (Asec2 n (ℓ + 1) q)) ∧
    (∀ q q' : ℤ, |q| ≤ ℓ → |q'| ≤ ℓ →
      rayleighInf β (Lloc β n) (Asec2 n ℓ q) = rayleighInf β (Lloc β n) (Asec2 n ℓ q')) := by sorry

end DaviesMFHeis
