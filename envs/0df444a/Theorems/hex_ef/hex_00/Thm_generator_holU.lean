-- Prove2me | Theorems.hex_ef.hex_00.Thm_generator_holU
-- name    : generator_holU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:05.221039+00:00
-- url     : https://prove2.me/theorems/ef002976-9154-5997-b0c3-62164be76c67
-- title:
--   generator hol U: generator hol U
-- statement:
--   `-i U_r^* ∂_r U_r = L_{r,k}` on `[0, b]`, for `0 < b < 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L808-L831
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L808-L831

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem generator_holU (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) {r : ℝ} (hr : r ∈ Icc 0 b) (hA : IsSelfAdjoint (holA G k r)) :
    generator (holU G k) b r = holL G k r := by sorry
