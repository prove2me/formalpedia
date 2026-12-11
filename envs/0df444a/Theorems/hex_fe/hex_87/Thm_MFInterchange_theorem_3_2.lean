-- Prove2me | Theorems.hex_fe.hex_87.Thm_MFInterchange_theorem_3_2
-- name    : MFInterchange.theorem_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:39.50837+00:00
-- url     : https://prove2.me/theorems/fe8702ce-9556-5cc4-953a-2530dbf7e84b
-- title:
--   Theorem 3.2 — $-\mathcal L_{\rm loc}\ge\frac1n$ on $\mathcal K_d$ and $\ge\frac1{C_1e^{C_2\beta}}$ on $\mathrm{comm}(S_n)^{\perp\rho}$, every $n\ge2$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For every $d\ge2$ there are $C_1,C_2>0$ such that for every Gell-Mann family, every $\beta>0$ and every $n\ge2$: (i) $\mathrm{Re}\langle O,-\mathcal L_{\rm loc}O\rangle_\rho\ge\frac1n\|O\|_\rho^2$ for all $O\in\mathcal K_d$, and $\lambda_{\min}(-\mathcal L_{\rm loc}|_{\mathcal K_d})\ge\frac1n$; (ii) $\mathrm{Re}\langle O,-\mathcal L_{\rm loc}O\rangle_\rho\ge\frac1{C_1e^{C_2\beta}}\|O\|_\rho^2$ for all $O\in\mathrm{comm}(S_n)^{\perp\rho}$, and $\lambda_{\min}(-\mathcal L_{\rm loc}|_{\mathrm{comm}(S_n)^{\perp\rho}})\ge\frac1{C_1e^{C_2\beta}}$ (in particular it is $\Omega_{\beta,d}(1)$).
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: gap / λ_min real numbers → EReal-valued gap/gapOn/minSpecOn (published DaviesMFHeis), an eigenvalue μ of L read as −Re μ, infimum of an empty set = ⊤; reason: Lean convention; the generators are KMS self-adjoint with real spectrum and the sets are non-empty for n ≥ 2
--   - reading: C_1, C_2 > 0 "depending only on d"; "−L ≥ c on V" → ∃ C_1 C_2 after d and before the Gell-Mann family, β and n; −L ≥ c on V as Re⟨O,−LO⟩_ρ ≥ c‖O‖²_ρ for O ∈ V, stated together with the eigenvalue form; reason: the quantifier order the sentence states; the quadratic-form order is the paper's (KMS inner product, p. 10)
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Theorem 3.2, p. 14

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Theorem 3.2** (arXiv:2610.01987v2, p. 14). There are `C₁, C₂ > 0` depending only on `d` such
that for every `n ≥ 2`: (i) `−L_loc ≥ 1/n` on `K_d`, so `λ_min(−L_loc|K_d) ≥ 1/n`;
(ii) `−L_loc ≥ 1/(C₁ e^{C₂β})` on `comm(S_n)^{⊥ρ}`, so `λ_min(−L_loc|comm(S_n)^{⊥ρ}) ≥ 1/(C₁e^{C₂β})`. -/
theorem theorem_3_2 (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (G : GellMann d) (β : ℝ), 0 < β → ∀ n : ℕ, 2 ≤ n →
      ((∀ O ∈ Kd d n β, (1 / (n : ℝ)) * kmsN β O ^ 2 ≤ (kms β O (-(Lloc G β n O))).re) ∧
        (((1 / (n : ℝ) : ℝ) : EReal) ≤ DaviesMFHeis.minSpecOn (Lloc G β n) (Kd d n β))) ∧
      ((∀ O ∈ SnPerp d n β, 1 / (C₁ * Real.exp (C₂ * β)) * kmsN β O ^ 2 ≤
          (kms β O (-(Lloc G β n O))).re) ∧
        (((1 / (C₁ * Real.exp (C₂ * β)) : ℝ) : EReal) ≤
          DaviesMFHeis.minSpecOn (Lloc G β n) (SnPerp d n β))) := by sorry

end MFInterchange
