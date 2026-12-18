-- Prove2me | Theorems.hex_ee.hex_5b.Thm_SubsysComplexity_Moments_eq_C39
-- name    : SubsysComplexity.Moments.eq_C39
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:42.511865+00:00
-- url     : https://prove2.me/theorems/ee5bc471-5992-590f-ad79-fa700e206797
-- title:
--   Eq. (C.39) — Haar moment bound $\mathbb E_{\mu_H}[(\operatorname{tr}\rho\sigma)^k]\le k!/D_A^k$
-- statement:
--   With $U$ Haar-random on $U(D)$, $D=D_AD_B$, a fixed unit vector $|\psi\rangle\in\mathbb C^{D_A}\otimes\mathbb C^{D_B}$, $\rho=\operatorname{tr}_B(U|\psi\rangle\langle\psi|U^\dagger)$ and a fixed density matrix $\sigma$ on $A$, for every $k\in\mathbb N$
--   $$\mathbb E_{\mu_H}\big[(\operatorname{tr}\rho\sigma)^k\big]\le\frac{\sum_{\pi\in S_k}D_B^{\ell(\pi)}}{D(D+1)\cdots(D+k-1)}\le\frac{k!\,D_B^k}{D^k}=\frac{k!}{D_A^k},$$
--   where $\ell(\pi)$ is the number of cycles of $\pi$, fixed points included.
--
--   This is the Haar case of Proposition 1.
--
--   Differences from the source:
--   - generalization: qubit subsystems: D_A = 2^{n_A}, D_B = 2^{n_B} (q = 2), A a subset of the n qubits → arbitrary finite bases ιA, ιB with D_A = card ιA, D_B = card ιB and the whole system indexed by ιA × ιB; reason: only the tensor structure C^D = C^{D_A} ⊗ C^{D_B} is used; the qubit case is ιA = (Fin n_A → Fin 2), ιB = (Fin n_B → Fin 2) after a fixed relabelling of qubits
--   - encoding: tr(ρσ) → the real part (ρσ).trace.re; reason: tr(ρσ) is real for Hermitian ρ, σ; same values
-- source:
--   Y. Fan, N. Hunter-Jones, A. Karch, S. Mittal, Sharp Transitions for Subsystem Complexity, arXiv:2510.18832v2, p. 44, Eq. (C.39)

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States

noncomputable section

namespace SubsysComplexity.Moments

open Matrix MeasureTheory QAdvFew.PoQOracle.Supplement
open scoped Matrix ComplexOrder

/-- **Eq. (C.39)** (arXiv:2510.18832v2, p. 44): Haar moment bound. With `U`, `ψ`, `ρ`, `σ` as in
Eq. (C.38) and `D = D_A D_B`,
`E_{µ_H}[(tr ρσ)^k] ≤ Σ_{π∈S_k} D_B^{ℓ(π)} / (D(D+1)⋯(D+k−1)) ≤ k! D_B^k / D^k = k!/D_A^k`. -/
theorem eq_C39 {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (k : ℕ) (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) :
    let D : ℝ := (Fintype.card ιA * Fintype.card ιB : ℕ)
    let DA : ℝ := Fintype.card ιA
    let DB : ℝ := Fintype.card ιB
    let E := ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k
      ∂(haarU (ιA × ιB))
    let S := (∑ π : Equiv.Perm (Fin k), DB ^ numCycles π) / ∏ i ∈ Finset.range k, (D + i)
    E ≤ S ∧ S ≤ (k.factorial : ℝ) * DB ^ k / D ^ k ∧
      (k.factorial : ℝ) * DB ^ k / D ^ k = (k.factorial : ℝ) / DA ^ k := by sorry

end SubsysComplexity.Moments
