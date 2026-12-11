-- Prove2me | Theorems.hex_f0.hex_5e.Thm_DaviesMFHeis_theorem_3_1
-- name    : DaviesMFHeis.theorem_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:23.884546+00:00
-- url     : https://prove2.me/theorems/f05e512c-7720-52d2-978b-59ff66a6b0ec
-- title:
--   Theorem 3.1 — $\mathcal L_{\rm loc}$ is an intertwiner for $SU(2)\times S_n$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Theorem 3.1 ($\mathcal L_{\rm loc}$ is an intertwiner).** For every $\beta\ge0$, $n\ge1$, $X$ and $(U,\sigma)\in SU(2)\times S_n$,
--
--   $$\mathcal L_{\rm loc}\big(\Delta_{U,\sigma}(X)\big)=\Delta_{U,\sigma}\big(\mathcal L_{\rm loc}(X)\big),\qquad \Delta_{U,\sigma}(X)=(U^{\otimes n}\sigma)X(U^{\otimes n}\sigma)^{-1}.$$
--
--   By Schur's lemma this lets the dynamics be analysed sector by sector.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: (U^{⊗n}σ) X (U^{⊗n}σ)^{−1} → MFHeisGibbs.Delta U σ X = (U^{⊗n}σ) X (U^{⊗n}σ)†; reason: U^{⊗n}σ is unitary, so its inverse is its adjoint
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Theorem 3.1, p. 10

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Theorem 3.1** (p. 10). `L_loc` is an intertwiner for `SU(2) × S_n`:
`L_loc(Δ_{U,σ}(X)) = Δ_{U,σ}(L_loc(X))` for every `X` and `(U, σ) ∈ SU(2) × S_n`. -/
theorem theorem_3_1 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n)
    (U : Matrix.specialUnitaryGroup Bool ℂ) (σ : Equiv.Perm (Fin n)) (X : Op n) :
    Lloc β n (Delta (U : Matrix Bool Bool ℂ) σ X) =
      Delta (U : Matrix Bool Bool ℂ) σ (Lloc β n X) := by sorry

end DaviesMFHeis
