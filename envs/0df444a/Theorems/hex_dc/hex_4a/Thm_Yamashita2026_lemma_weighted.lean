-- Prove2me | Theorems.hex_dc.hex_4a.Thm_Yamashita2026_lemma_weighted
-- name    : Yamashita2026.lemma_weighted
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:37:52.906161+00:00
-- url     : https://prove2.me/theorems/dc4a47c0-071e-5baf-954f-a1f6501683dc
-- title:
--   Lemma 3: <|X|^2>_omega >= lambda_1(omega) lambda_2(omega) sum_(i != j) |X_ij|^2 / omega_ii in any orthonormal basis
-- statement:
--   For positive definite omega, any X and any orthonormal basis (columns of a unitary W, X_ij = (W^H X W)_ij, omega_ii = (W^H omega W)_ii), Tr(omega X^H X) >= lambda_1(omega) lambda_2(omega) sum over i != j of |X_ij|^2 / omega_ii.
-- source:
--   H. Yamashita, K. Koshihara, A. Mayumi and G. Kimura, Separating State Dependence from Noncommutativity in Quantum Uncertainty Relations, arXiv:2611.38371 (2026), Lemma 3 (CalculatingWeightedNorm)

import Definitions.hex_00.hex_43.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem lemma_weighted {d : ℕ} (ω X W : Mat d) (hω : ω.PosDef)
    (hW : W ∈ unitaryGroup (Fin d) ℂ) :
    lam ω 0 * lam ω 1 * ∑ i, ∑ j,
        (if i = j then 0 else ‖(Wᴴ * X * W) i j‖ ^ 2 / ((Wᴴ * ω * W) i i).re)
      ≤ (expect ω (Xᴴ * X)).re := by
  sorry

end Yamashita2026
