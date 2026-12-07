-- Prove2me | Theorems.hex_f3.hex_83.Thm_AdessoEoF_theorem_2
-- name    : AdessoEoF.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:16.405435+00:00
-- url     : https://prove2.me/theorems/f3835d6a-11a3-5aed-8bc3-f1050889364f
-- title:
--   Theorem 2 — many-pair affine extremality $E(\psi)+\sum_j\lambda_{q_j,t_j}[\langle\hat D^{(j)}\rangle_\psi-d_{t_j}(q_j)]\ge\sum_j\mathcal E(q_j)$
-- statement:
--   For $m\ge1$ pairs of modes $(A_j,B_j)$, with $A=A_1\cdots A_m$ and $B=B_1\cdots B_m$, let $\hat D^{(j)}$ be the generalized EPR observable $(t_ja_j-b_j^\dagger)^\dagger(t_ja_j-b_j^\dagger)$ of the $j$-th pair with gain $t_j$, where the roles of $a_j$ and $b_j$ may be exchanged independently for each pair. For every normalized pure state $|\psi\rangle$ of $A:B$ with finite mean energy and all $0<q_j<t_j\le1$,
--
--   $$
--   E(\psi)+\sum_j\lambda_{q_j,t_j}\big[\langle\hat D^{(j)}\rangle_\psi-d_{t_j}(q_j)\big]\ge\sum_j\mathcal E(q_j),
--   $$
--
--   where $E(\psi)=S(\rho_A)$ is the entanglement across $A:B$.
--
--   Averaged over decompositions, this gives superadditivity bounds, additivity of $E_F$ on products of two-mode Gaussian states, and $E_C=E_F=E_F^G$.
--
--   Differences from the source:
--   - encoding: the real inequality (19) → $E(\psi)+\sum_j\lambda_{q_j,t_j}\langle\hat D^{(j)}\rangle_\psi\ge\sum_j[\mathcal E(q_j)+\lambda_{q_j,t_j}d_{t_j}(q_j)]$ in $[0,\infty]$; reason: all terms are nonnegative; moving the terms $-\lambda_jd_{t_j}(q_j)$ across changes no instance
--   - encoding: states and operators on the Fock space → coefficient functions and Fock-basis matrices; one mode has index type `Unit → ℕ` ($\cong\mathbb N$); reason: a separable Hilbert space with its Fock basis; same instances
--   - encoding: $E(\psi)=S(\rho_A)=-\sum_k c_k^2\ln c_k^2$ → von Neumann entropy (nats) of $\mathrm{Tr}_B|\psi\rangle\langle\psi|$ from a spectral decomposition, valued in $[0,\infty]$; reason: the eigenvalues of $\rho_A$ are the squared Schmidt coefficients; same value
--   - encoding: the roles of $a_j$ and $b_j$ may be exchanged → an orientation $o_j\in\{\text{false},\text{true}\}$ for each pair, $\hat D^{(j)}$ built from $t_ja_j-b_j^\dagger$ or $t_jb_j-a_j^\dagger$, universally quantified; reason: every choice of orientations is covered
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Theorem 2, p. 3, Eq. (19); Sec. S6, Eq. (S77), p. 12

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock

open scoped ENNReal

namespace AdessoEoF

/-- **Theorem 2 (many-pair affine extremality).** arXiv:2608.01909v3, Theorem 2, p. 3, Eq. (19).
For `m ≥ 1` pairs of modes `(A_j, B_j)` (cut `A = A₁⋯Aₘ : B = B₁⋯Bₘ`), every normalized pure state
`ψ` of `A:B` with finite mean energy, all `0 < q_j < t_j ≤ 1` and every choice of orientation
`o_j` of the EPR observable `D̂^{(j)}` of the `j`-th pair (gain `t_j`; `o_j = true` exchanges the
roles of `a_j` and `b_j`):
`E(ψ) + ∑ⱼ λ_{q_j,t_j} [⟨D̂^{(j)}⟩_ψ − d_{t_j}(q_j)] ≥ ∑ⱼ ℰ(q_j)`,
stated in `[0, ∞]` as `E(ψ) + ∑ⱼ λ_{q_j,t_j} ⟨D̂^{(j)}⟩_ψ ≥ ∑ⱼ [ℰ(q_j) + λ_{q_j,t_j} d_{t_j}(q_j)]`. -/
theorem theorem_2 (m : ℕ) (hm : 1 ≤ m) (ψ : BiIdx (Fin m) (Fin m) → ℂ) (hψ : IsUnitVec ψ)
    (hE : energyVec ψ < ⊤) (q t : Fin m → ℝ) (hq : ∀ j, 0 < q j) (hqt : ∀ j, q j < t j)
    (ht : ∀ j, t j ≤ 1) (o : Fin m → Bool) :
    ENNReal.ofReal (∑ j, (calE (q j) + lam (q j) (t j) * dt (t j) (q j))) ≤
      entEntropy ψ + ∑ j, ENNReal.ofReal (lam (q j) (t j)) * eprExp (o j) (t j) j j ψ := by sorry

end AdessoEoF
