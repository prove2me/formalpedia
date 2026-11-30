-- Prove2me | Theorems.hex_e8.hex_30.Thm_Gleason_frameFunction_regular_sphere
-- name    : Gleason.frameFunction_regular_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:38:57.79809+00:00
-- url     : https://prove2.me/theorems/e8303773-aed2-4e0f-b59e-11c8f57c75af
-- title:
--   Gleason: frame Function regular sphere
-- statement:
--   ★★ **Gleason's core lemma (CKM, the Theorem of §3).** Every nonnegative frame function on
--   the unit sphere of `ℝ³` is the restriction of a symmetric quadratic form.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L515-L692
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L515-L692

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.frameFunction_regular_sphere (f : EuclideanSpace ℝ (Fin 3) → ℝ) {W : ℝ}
    (hf : IsFrameFunction ℝ f W) (h0 : ∀ x, ‖x‖ = 1 → 0 ≤ f x) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ ∀ x, ‖x‖ = 1 → f x = ⇑x ⬝ᵥ (A *ᵥ ⇑x) := by sorry
