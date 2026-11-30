-- Prove2me | Theorems.hex_dd.hex_c2.Thm_GleasonFinite_toMat_apply
-- name    : GleasonFinite.toMat_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:10:17.589801+00:00
-- url     : https://prove2.me/theorems/ddc24a5c-d99f-4bc0-9022-67ace9fdd44b
-- title:
--   Gleason Finite: to Mat apply
-- statement:
--   The Gleason Finite construction uses the to Mat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean#L50-L53
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean#L50-L53

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge
set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis Module
open scoped ComplexOrder
open GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

theorem GleasonFinite.toMat_apply (A : H →L[ℂ] H) :
    toMat A = LinearMap.toMatrix (stdOrthonormalBasis ℂ H).toBasis
      (stdOrthonormalBasis ℂ H).toBasis (A : H →ₗ[ℂ] H) := by sorry
