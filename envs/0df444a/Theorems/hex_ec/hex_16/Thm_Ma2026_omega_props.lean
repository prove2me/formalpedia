-- Prove2me | Theorems.hex_ec.hex_16.Thm_Ma2026_omega_props
-- name    : Ma2026.omega_props
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:45:35.210928+00:00
-- url     : https://prove2.me/theorems/ec1679a0-d48f-5b85-96b5-3718e40fb6b3
-- title:
--   The symplectic form is antisymmetric and squares to minus the identity
-- statement:
--   For every number of modes k, Omega_k^T = -Omega_k and Omega_k^2 = -I.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Section 5, properties of Omega

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem omega_props (k : ℕ) : (Omega k)ᵀ = -Omega k ∧ Omega k * Omega k = -1 := by
  sorry

end Ma2026
