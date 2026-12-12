-- Prove2me | Theorems.hex_e1.hex_75.Thm_QDriftCompiler_eq_B8
-- name    : QDriftCompiler.eq_B8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:50.40053+00:00
-- url     : https://prove2.me/theorems/e1754975-26cc-580d-8e59-7fd00e794dc7
-- title:
--   Eqs. (B6)–(B8) — expansion $\mathcal E=1\!\!1+\frac\tau\lambda\mathcal L+\sum_j\frac{h_j}\lambda\sum_{n\ge2}\frac{\tau^n\mathcal L_j^n}{n!}$
-- statement:
--   Setting: $\mathbb C^d$ with $d\times d$ complex matrices as operators; $H=\sum_{j=1}^L h_jH_j$ with $L\ge1$, every $H_j$ Hermitian with $\|H_j\|\le1$ (operator norm), every $h_j>0$, $\lambda=\sum_jh_j$. Let $\mathcal E(\rho)=\sum_j\frac{h_j}{\lambda}e^{i\tau H_j}\rho e^{-i\tau H_j}$. For every real $\tau$ and every operator $\rho$, each tail $\sum_{n\ge2}\frac{\tau^n}{n!}\mathcal L_j^n(\rho)$ converges and
--
--   $$\mathcal E(\rho)=\sum_j\frac{h_j}{\lambda}e^{\tau\mathcal L_j}(\rho)=\rho+\sum_j\frac{h_j\tau}{\lambda}\mathcal L_j(\rho)+\sum_j\frac{h_j}{\lambda}\sum_{n=2}^\infty\frac{\tau^n\mathcal L_j^n(\rho)}{n!}=\rho+\frac\tau\lambda\mathcal L(\rho)+\sum_j\frac{h_j}{\lambda}\sum_{n=2}^\infty\frac{\tau^n\mathcal L_j^n(\rho)}{n!}.$$
--
--   Differences from the source:
--   - generalization: every H_j normalised, ‖H_j‖ = 1 (p. 2) → opNorm (Hs j) ≤ 1; reason: the argument uses only ‖H_j‖ ≤ 1; normalised terms satisfy it, so the statement specializes to the source
--   - generalization: τ a positive real (App. B) → every real τ; reason: the expansion is an identity of convergent series valid for every τ; positive τ is a special case
--   - encoding: terms j = 1, …, L → j : Fin L (0-based); reason: relabelling of the index set; same instances
--   - encoding: identities between series of superoperators → the same identities applied to every operator ρ, with Summable/HasSum and tsum in the matrix space; reason: two linear maps are equal iff they agree on every ρ; Summable/HasSum assert the convergence the source takes for granted, so no tsum junk value is used
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, Eq. (B8) (p. 6)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Eqs. (B6)-(B8) (p. 6): for every `τ` and every operator `ρ`,
`E(ρ) = Σ_j (h_j/λ) e^{τL_j}(ρ)` (B6) and the tails `Σ_{n≥2} τⁿ L_jⁿ(ρ)/n!` converge with
`E(ρ) = ρ + Σ_j (h_jτ/λ) L_j(ρ) + Σ_j (h_j/λ) Σ_{n≥2} τⁿ L_jⁿ(ρ)/n!` (B7)
`     = ρ + (τ/λ) L(ρ) + Σ_j (h_j/λ) Σ_{n≥2} τⁿ L_jⁿ(ρ)/n!` (B8). -/
theorem eq_B8 {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) (τ : ℝ) (ρ : Op d) :
    (∀ j, Summable (fun n : ℕ =>
        (((τ ^ (n + 2) / ((n + 2).factorial : ℝ)) : ℝ) : ℂ) • ((liouvillian (Hs j) ^ (n + 2)) ρ))) ∧
    qdriftChannel h Hs τ ρ = ∑ j, (((h j / lam h : ℝ)) : ℂ) • expConj (Hs j) τ ρ ∧
    qdriftChannel h Hs τ ρ =
      ρ + ∑ j, (((h j * τ / lam h : ℝ)) : ℂ) • liouvillian (Hs j) ρ +
        ∑ j, (((h j / lam h : ℝ)) : ℂ) • ∑' n : ℕ,
          (((τ ^ (n + 2) / ((n + 2).factorial : ℝ)) : ℝ) : ℂ) • ((liouvillian (Hs j) ^ (n + 2)) ρ) ∧
    qdriftChannel h Hs τ ρ =
      ρ + (((τ / lam h : ℝ)) : ℂ) • liouvillian (hamiltonian h Hs) ρ +
        ∑ j, (((h j / lam h : ℝ)) : ℂ) • ∑' n : ℕ,
          (((τ ^ (n + 2) / ((n + 2).factorial : ℝ)) : ℝ) : ℂ) • ((liouvillian (Hs j) ^ (n + 2)) ρ) := by sorry

end QDriftCompiler
