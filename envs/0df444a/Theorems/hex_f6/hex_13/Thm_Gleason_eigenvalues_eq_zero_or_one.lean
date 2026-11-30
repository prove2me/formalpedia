-- Prove2me | Theorems.hex_f6.hex_13.Thm_Gleason_eigenvalues_eq_zero_or_one
-- name    : Gleason.eigenvalues_eq_zero_or_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:44:49.496386+00:00
-- url     : https://prove2.me/theorems/f613632d-aeb9-4d2e-98a4-68669a110446
-- title:
--   Gleason: eigenvalues eq zero or one
-- statement:
--   The eigenvalues of an orthogonal projection are `0` or `1`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L177-L196
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L177-L196

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}

theorem Gleason.eigenvalues_eq_zero_or_one {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P)
    (hPh : P.IsHermitian) (i : Fin N) : hPh.eigenvalues i = 0 ∨ hPh.eigenvalues i = 1 := by sorry
