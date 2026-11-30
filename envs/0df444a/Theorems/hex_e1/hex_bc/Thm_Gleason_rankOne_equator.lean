-- Prove2me | Theorems.hex_e1.hex_bc.Thm_Gleason_rankOne_equator
-- name    : Gleason.rankOne_equator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:16.54134+00:00
-- url     : https://prove2.me/theorems/e1bc9c24-56d7-478d-a46e-677c83dc45f9
-- title:
--   Gleason: rank One equator
-- statement:
--   The equator pair spans the same projector as `(x, y)`:
--   `|w⟩⟨w| + |w'⟩⟨w'| = |x⟩⟨x| + |y⟩⟨y|`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L175-L188
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L175-L188

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}

theorem Gleason.rankOne_equator (x y : EuclideanSpace ℂ (Fin N)) :
    rankOne (invSqrtTwo • (x + y))
        + rankOne (invSqrtTwo • (Complex.I • (x - y)))
      = rankOne x + rankOne y := by sorry
