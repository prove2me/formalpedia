-- Prove2me | Theorems.hex_f4.hex_1b.Thm_QDriftCompiler_eq_B4
-- name    : QDriftCompiler.eq_B4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:49.990962+00:00
-- url     : https://prove2.me/theorems/f41b882c-c8be-5e03-be6f-45b4cb8d1809
-- title:
--   Eq. (B4) — $\mathcal L=\sum_jh_j\mathcal L_j$
-- statement:
--   Setting: $\mathbb C^d$ with $d\times d$ complex matrices as operators; $H=\sum_{j=1}^L h_jH_j$ with $L\ge1$, every $H_j$ Hermitian with $\|H_j\|\le1$ (operator norm), every $h_j>0$, $\lambda=\sum_jh_j$. With $\mathcal L(\rho)=i(H\rho-\rho H)$ and $\mathcal L_j(\rho)=i(H_j\rho-\rho H_j)$: $\mathcal L=\sum_jh_j\mathcal L_j$ as superoperators.
--
--   Differences from the source:
--   - generalization: every H_j normalised, ‖H_j‖ = 1 (p. 2) → opNorm (Hs j) ≤ 1; reason: the argument uses only ‖H_j‖ ≤ 1; normalised terms satisfy it, so the statement specializes to the source
--   - encoding: terms j = 1, …, L → j : Fin L (0-based); reason: relabelling of the index set; same instances
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, Eq. (B4) (p. 6)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Eq. (B4) (p. 6): the Liouvillian of `H = Σ_j h_j H_j` is
`L = Σ_j h_j L_j`, with `L_j(ρ) = i(H_jρ − ρH_j)`. -/
theorem eq_B4 {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) :
    liouvillian (hamiltonian h Hs) = ∑ j, (h j : ℂ) • liouvillian (Hs j) := by sorry

end QDriftCompiler
