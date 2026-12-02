-- Prove2me | Theorems.hex_f6.hex_db.Thm_UnitaryProducts_same_band_indices_of_small_perturbation
-- name    : UnitaryProducts.same_band_indices_of_small_perturbation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:19:57.482302+00:00
-- url     : https://prove2.me/theorems/f6dba96d-f0fa-5e65-8b79-52b04db934ae
-- title:
--   Unitary Products: same band indices of small perturbation
-- statement:
--   Weyl preserves each selected ordered index, not just the number of selected eigenvalues: if
--   $A$ has a collar of width $\gamma$ around $[m - r, m + r]$ and $\|A - D\| < \gamma/2$, then
--   $\lambda_i(A)$ lies in the window iff $\lambda_i(D)$ lies in the window widened by $\gamma/2$.
--   In the unnumbered endpoint-transfer estimate, this makes $P_J(D_t)$ the projector onto the indices
--   of the band (Weyl).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ExactGap.lean#L97-L107
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ExactGap.lean#L97-L107

module
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.same_band_indices_of_small_perturbation {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {m r γ : ℝ}
    (hg : HasGap hA m r γ) (hsmall : ‖A - D‖ < γ / 2) (i : Fin d) :
    |hA.eigenvalues i-m| ≤ r ↔ |hD.eigenvalues i-m| ≤ r+γ/2 := by sorry
