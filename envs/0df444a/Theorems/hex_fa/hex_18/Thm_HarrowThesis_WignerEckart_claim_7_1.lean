-- Prove2me | Theorems.hex_fa.hex_18.Thm_HarrowThesis_WignerEckart_claim_7_1
-- name    : HarrowThesis.WignerEckart.claim_7_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:17:54.411984+00:00
-- url     : https://prove2.me/theorems/fa18afe5-9315-5955-afa4-ab902118cd08
-- title:
--   Claim 7.1 — $M^\lambda_{\mu\nu}=N^\lambda_{\mu\nu}$, and $M^\lambda_{\mu\nu}\ne0$ only when $|\lambda|=|\mu|+|\nu|$
-- statement:
--   (1) For all $k,m\ge0$ and $\mu\in I_{d,k}$, $\nu\in I_{d,m}$, $\lambda\in I_{d,k+m}$: the $U_d$ Clebsch–Gordan multiplicity $M^\lambda_{\mu\nu}=\dim\mathrm{Hom}(Q^d_\lambda,Q^d_\mu\otimes Q^d_\nu)^{U_d}$ equals the multiplicity $N^\lambda_{\mu\nu}$ of $P_\mu\hat\otimes P_\nu$ in the restriction of the $S_{k+m}$-irrep $P_\lambda$ to $S_k\times S_m$ (Eq. (7.13)), $S_k\times S_m$ embedded as the permutations leaving $\{1,\dots,k\}$ and $\{k+1,\dots,k+m\}$ invariant.
--   (2) (Corollary.) For all $\mu,\nu,\lambda\in\mathbb Z^d_{++}$, $M^\lambda_{\mu\nu}\ne0$ implies $|\lambda|=|\mu|+|\nu|$.
--
--   Differences from the source:
--   - generalization: 1 ≤ k ≤ n (n = k + m) → every k, m ≥ 0; reason: the added case k = 0 (S_0 × S_m = S_m) is also true (M^λ_{∅ν} = N^λ_{∅ν} = δ_{λν}); the source range is the case k ≥ 1
--   - generalization: U_d with d ≥ 1 → every d ≥ 0; reason: at d = 0 only empty shapes exist (k = m = 0), M = N = 1 and |λ| = |μ| + |ν| = 0, so both parts hold; for d ≥ 1 the statement is the source's
--   - reading: M^λ_{μν} = N^λ_{μν} with N defined for μ ∈ I_k, ν ∈ I_{n−k}, λ ∈ I_n → part (1) for μ, ν, λ with at most d rows; reason: M^λ_{μν} is a U_d multiplicity, defined only for μ, ν, λ ∈ ℤ^d_{++}; the proof (Eq. (7.14)) indexes μ ∈ I_{d,k}, ν ∈ I_{d,n−k}, λ ∈ I_{d,n}
--   - encoding: multiplicities in Eqs. (5.4), (7.13); P_λ → finrank of the intertwiner spaces Hom(Q_λ, Q_μ ⊗ Q_ν)^{U_d} and Hom(P_μ ⊗ P_ν, P_λ↓)^{S_k × S_m}; the published Specht module; reason: Eq. (5.3) identifies each multiplicity space with such a Hom space; same instances
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Claim 7.1 and its corollary, p. 144

import Mathlib
import Definitions.hex_1d.hex_70.Def_HarrowThesis_WignerEckart_Basic

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HarrowThesis.WignerEckart

open QAlgorithms.Schur

/-- Harrow, arXiv:quant-ph/0512255v1, Claim 7.1 and its corollary, p. 144.
(1) For `μ ∈ I_{d,k}`, `ν ∈ I_{d,m}`, `λ ∈ I_{d,k+m}`, the `U_d` Clebsch–Gordan multiplicity
`M^λ_{μν} = dim Hom(Q^d_λ, Q^d_μ ⊗ Q^d_ν)^{U_d}` equals the multiplicity `N^λ_{μν}` of
`P_μ ⊗̂ P_ν` in the restriction of `P_λ` to `S_k × S_m ⊂ S_{k+m}` (Eq. (7.13)).
(2) For all `μ, ν, λ ∈ ℤ^d_{++}`, `M^λ_{μν} ≠ 0` implies `|λ| = |μ| + |ν|`. -/
theorem claim_7_1 (d : ℕ) :
    (∀ (k m : ℕ) (mu : Partition d k) (nu : Partition d m) (lam : Partition d (k + m)),
      cgMultiplicity mu nu lam = restrictionMultiplicity mu nu lam) ∧
    (∀ (k m n : ℕ) (mu : Partition d k) (nu : Partition d m) (lam : Partition d n),
      cgMultiplicity mu nu lam ≠ 0 → n = k + m) := by sorry

end HarrowThesis.WignerEckart
