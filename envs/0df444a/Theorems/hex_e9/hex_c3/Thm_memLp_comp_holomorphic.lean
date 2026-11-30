-- Prove2me | Theorems.hex_e9.hex_c3.Thm_memLp_comp_holomorphic
-- name    : memLp_comp_holomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:48.713725+00:00
-- url     : https://prove2.me/theorems/e9c3a008-030f-435d-bb09-a7a91acc48c1
-- title:
--   mem Lp comp holomorphic: mem Lp comp holomorphic
-- statement:
--   Pullback of `L²` functions by a holomorphic map with derivative bounded below.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7258-L7282
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7258-L7282

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem memLp_comp_holomorphic {s : Set ℂ} (hs : IsOpen s) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G s) (hinj : InjOn G s) {c : ℝ} (hc : 0 < c)
    (hcG : ∀ η ∈ s, c ≤ ‖deriv G η‖) {u : ℂ → ℝ} (hum : StronglyMeasurable u)
    (hu : MemLp u 2 (volume.restrict (G '' s))) :
    MemLp (u ∘ G) 2 (volume.restrict s) := by sorry
