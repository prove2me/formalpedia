-- Prove2me | Theorems.hex_dd.hex_4e.Thm_DCPSim_lemma_B_1
-- name    : DCPSim.lemma_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:51.216528+00:00
-- url     : https://prove2.me/theorems/dd4e9205-031e-5892-8878-cde354fce817
-- title:
--   Lemma B.1 — $2g$ is a third-order phase polynomial iff $\operatorname{rank}M\le2$
-- statement:
--   Let $g(x)=g_0\oplus(\bigoplus_ia_ix_i)\oplus(\bigoplus_{i<j}M_{ij}x_ix_j)$ with $g_0\in\mathbb F_2$, $a\in\mathbb F_2^n$ and $M\in\mathbb F_2^{n\times n}$ symmetric with zero diagonal. Then the $\mathbb Z_8$-valued function $2g$ is a third-order phase polynomial if and only if $\operatorname{rank}M\le2$ (rank over $\mathbb F_2$).
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Lemma B.1, p. 30

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups

namespace DCPSim

/-- arXiv:2610.06811v1, Lemma B.1, p. 30. Let `g(x) = g₀ ⊕ (⊕ᵢ aᵢxᵢ) ⊕ (⊕_{i<j} M_{ij}xᵢxⱼ)` with
`g₀ ∈ 𝔽₂`, `a ∈ 𝔽₂ⁿ` and `M ∈ 𝔽₂^{n×n}` symmetric with zero diagonal. Then the `ℤ₈`-valued function
`2g` is a third-order phase polynomial iff `rank M ≤ 2` (rank over `𝔽₂`). -/
theorem lemma_B_1 {n : ℕ} (g₀ : ZMod 2) (a : Bits n) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) :
    IsThirdOrderPP (fun x : Bits n => 2 * bitCast (m := 8)
        (g₀ + ∑ i, a i * x i + ∑ i, ∑ j, (if i < j then M i j * x i * x j else 0))) ↔
      M.rank ≤ 2 := by sorry

end DCPSim
