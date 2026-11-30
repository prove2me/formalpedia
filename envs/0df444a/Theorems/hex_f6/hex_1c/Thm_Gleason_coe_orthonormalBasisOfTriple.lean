-- Prove2me | Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
-- name    : Gleason.coe_orthonormalBasisOfTriple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:59:11.377166+00:00
-- url     : https://prove2.me/theorems/f61c0eb9-aa29-4b06-aa51-0f61508c680f
-- title:
--   Gleason: coe orthonormal Basis Of Triple
-- statement:
--   The Gleason construction uses the coe orthonormal Basis Of Triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L152-L154
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L152-L154

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.coe_orthonormalBasisOfTriple {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv : Orthonormal ℝ v) : ⇑(orthonormalBasisOfTriple hv) = v := by sorry
