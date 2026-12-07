-- Prove2me | Theorems.hex_e8.hex_af.Thm_Kyprianou_Ch10_Bridges_stopped_levy_density_as_forward_mass
-- name    : Kyprianou.Ch10.Bridges.stopped_levy_density_as_forward_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:06:47.771687+00:00
-- url     : https://prove2.me/theorems/e8af0f15-7a72-53df-b42c-d486fa8df0c1
-- title:
--   The stopped Lévy density equals the normalized forward population mass
-- statement:
--   At a finite alive inverse clock this is the observed height. Beyond strict exit and at an infinite inverse clock both normalized weights are zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyDensity)

set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.stopped_levy_density_as_forward_mass
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (x t : Time) (w : Ω) :
    let σ := Clock.inverse (Clock.reciprocal X.path w) (t : Mass)
    (if σ = ⊤ then 0 else levyDensity X x σ.toNNReal w) =
      ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ)) := by sorry
