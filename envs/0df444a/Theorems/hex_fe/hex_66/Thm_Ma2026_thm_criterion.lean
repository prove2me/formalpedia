-- Prove2me | Theorems.hex_fe.hex_66.Thm_Ma2026_thm_criterion
-- name    : Ma2026.thm_criterion
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:52:53.726524+00:00
-- url     : https://prove2.me/theorems/fe66dc8b-ba1a-509a-af12-fa014d6b1080
-- title:
--   Theorem 5: H in the cone K is minimal iff the ranges of Phi_Omega(H) and Phi_OmegaTilde(H) meet only in zero
-- statement:
--   For a bipartite Gaussian system with mA and mB modes and H in the cone K (H symmetric with R = Phi_Omega(H) and S = Phi_OmegaTilde(H) positive semidefinite), H is minimal in K (no other H' in K with H - H' positive semidefinite) if and only if ran R and ran S intersect only in the zero vector.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Theorem 5 (thm-criterion)

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem thm_criterion (mA mB : ℕ) (H : Matrix (Idx mA mB) (Idx mA mB) ℝ) (hH : InK mA mB H) :
    (∀ H' : Matrix (Idx mA mB) (Idx mA mB) ℝ, InK mA mB H' → (H - H').PosSemidef → H' = H) ↔
      LinearMap.range (Phi (OmegaAB mA mB) H).mulVecLin ⊓
        LinearMap.range (Phi (OmegaTilde mA mB) H).mulVecLin = ⊥ := by
  sorry

end Ma2026
