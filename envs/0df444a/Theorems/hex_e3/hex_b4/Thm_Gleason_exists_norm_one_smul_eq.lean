-- Prove2me | Theorems.hex_e3.hex_b4.Thm_Gleason_exists_norm_one_smul_eq
-- name    : Gleason.exists_norm_one_smul_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:46:11.978879+00:00
-- url     : https://prove2.me/theorems/e3b40957-47f7-582e-9572-4aefa3b59934
-- title:
--   Gleason: exists norm one smul eq
-- statement:
--   Every nonzero vector is a positive multiple of a unit vector of `EuclideanSpace`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L74-L87
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L74-L87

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

theorem Gleason.exists_norm_one_smul_eq {x : Fin N → ℂ} (hx : x ≠ 0) :
    ∃ (r : ℝ) (v : EuclideanSpace ℂ (Fin N)), 0 < r ∧ ‖v‖ = 1 ∧ x = ((r : ℝ) : ℂ) • ⇑v := by sorry
