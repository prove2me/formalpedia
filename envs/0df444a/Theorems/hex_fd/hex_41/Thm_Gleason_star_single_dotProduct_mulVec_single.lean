-- Prove2me | Theorems.hex_fd.hex_41.Thm_Gleason_star_single_dotProduct_mulVec_single
-- name    : Gleason.star_single_dotProduct_mulVec_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:39:14.045238+00:00
-- url     : https://prove2.me/theorems/fd418f07-2e59-4e5f-a1d6-f14a77e6bfad
-- title:
--   Gleason: star single dot Product mul Vec single
-- statement:
--   The quadratic form at a standard basis vector is the diagonal entry.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L105-L108
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L105-L108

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

theorem Gleason.star_single_dotProduct_mulVec_single (A : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    star (⇑(EuclideanSpace.single i (1 : ℂ))) ⬝ᵥ (A *ᵥ ⇑(EuclideanSpace.single i (1 : ℂ)))
      = A i i := by sorry
