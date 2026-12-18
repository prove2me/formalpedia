-- Prove2me | Theorems.hex_db.hex_b9.Thm_ChanTomoPT_lemma_7_4
-- name    : ChanTomoPT.lemma_7_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:19.27194+00:00
-- url     : https://prove2.me/theorems/dbb9217b-3f55-5f48-aee3-d6cc06da8155
-- title:
--   Lemma 7.4 — Σ_{i,j} E|tr(Δ†U†|i⟩⟨j|_anc UΔ)|² ≤ 2(1+k)d1²/r
-- statement:
--   Let $H_A,H_B,H_{anc}$ have dimensions $d_1,d_2,r$ with $d_1/d_2\le r\le kd_1d_2$, $k\ge1$, $U\in\mathbb U_{rd_2}$ Haar random on $H_B\otimes H_{anc}$ and $\Delta:H_A\to H_B\otimes H_{anc}$ an isometry. Then $\sum_{i,j=1}^r\mathbb E[|\operatorname{tr}(\Delta^\dagger U^\dagger|i\rangle\langle j|_{anc}U\Delta)|^2]\le2(1+k)d_1^2/r$.
--
--   Differences from the source:
--   - encoding: expectations → integrability of each integrand plus the Bochner integral bound; reason: excludes the junk value of a non-integrable integral (trap 2)
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 7.4, p. 67

import Mathlib
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 7.4** (arXiv:2604.17369v2, Lemma 7.4, p. 67). Let `H_A, H_B, H_anc` have dimensions
`d1, d2, r` with `d1/d2 ≤ r ≤ k d1 d2` for some `k ≥ 1`, `U ∈ U_{r d2}` a Haar-random unitary on
`H_B ⊗ H_anc` and `Δ : H_A → H_B ⊗ H_anc` an isometry. Then
`∑_{i,j=1}^r E[|tr(Δ† U† |i⟩⟨j|_anc U Δ)|²] ≤ 2(1 + k) d1² / r`.

The expectation is over the normalized Haar measure; the conclusion also records that each
integrand is integrable, so the expectations are the paper's. -/
theorem lemma_7_4 (d1 d2 r : ℕ) (k : ℝ) (hk : 1 ≤ k) (h1 : (d1 : ℝ) / d2 ≤ r)
    (h2 : (r : ℝ) ≤ k * d1 * d2) (Δ : Matrix (Fin d2 × Fin r) (Fin d1) ℂ) (hΔ : IsIsometry Δ) :
    (∀ i j : Fin r, Integrable (fun U : Matrix.unitaryGroup (Fin d2 × Fin r) ℂ =>
        ‖Matrix.trace (Δᴴ * star (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * ancUnit d2 r i j *
          (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * Δ)‖ ^ 2)
        (QAdvFew.PoQOracle.Supplement.haarU (Fin d2 × Fin r))) ∧
    ∑ i : Fin r, ∑ j : Fin r, ∫ U, ‖Matrix.trace (Δᴴ *
        star (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * ancUnit d2 r i j *
          (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * Δ)‖ ^ 2
        ∂QAdvFew.PoQOracle.Supplement.haarU (Fin d2 × Fin r) ≤ 2 * (1 + k) * (d1 : ℝ) ^ 2 / r := by sorry

end ChanTomoPT
