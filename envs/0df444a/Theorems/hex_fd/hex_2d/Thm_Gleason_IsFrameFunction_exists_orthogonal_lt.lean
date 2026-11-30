-- Prove2me | Theorems.hex_fd.hex_2d.Thm_Gleason_IsFrameFunction_exists_orthogonal_lt
-- name    : Gleason.IsFrameFunction.exists_orthogonal_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:18:59.410093+00:00
-- url     : https://prove2.me/theorems/fd2dba9b-f83e-4048-8c7e-cf68fa6162cc
-- title:
--   Is Frame Function: exists orthogonal lt
-- statement:
--   **P4.** Let `M` bound `f` above on the sphere and let `m` be approached from above by
--   values of `f` (for instance `M = sup f`, `m = inf f`). If `f s > M − ξ`, then some unit `t ⟂ s`
--   has `f t < m + ξ`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L226-L246
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L226-L246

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
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}

theorem Gleason.IsFrameFunction.exists_orthogonal_lt (hf : IsFrameFunction ℝ f W) {M m : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    (hm : ∀ δ : ℝ, 0 < δ → ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ f u < m + δ)
    {ξ : ℝ} {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) (hfs : M - ξ < f s) :
    ∃ t : EuclideanSpace ℝ (Fin 3), ‖t‖ = 1 ∧ ⟪s, t⟫_ℝ = 0 ∧ f t < m + ξ := by sorry
