-- Prove2me | Theorems.hex_ee.hex_11.Thm_Kyprianou_Ch10_LampertiRepair_original_restored_path_joint_law
-- name    : Kyprianou.Ch10.LampertiRepair.original_restored_path_joint_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:51:42.180858+00:00
-- url     : https://prove2.me/theorems/ee119edb-e4a8-579a-bef8-e9b167315566
-- title:
--   The reconstructed original path inherits the genuine joint raw and killing law
-- statement:
--   Use equality of the externally killed laws and the same independent continuation to transport the restored joint law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.original_restored_path_joint_law {Ω D C N A V : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace C] [MeasurableSpace N] [MeasurableSpace A] [MeasurableSpace V]
    (P : Measure Ω) (R : Measure D) (E : Measure C) (Q : Measure N)
    [SFinite P] [SFinite R] [SFinite E] [SFinite Q]
    (F : Ω → A) (G : D × C → A) (decode : A × N → C × V)
    (hF : Measurable F) (hG : Measurable G) (hD : Measurable decode)
    (hLaw : P.map F = (R.prod E).map G)
    (path : D → V)
    (hRaw : (E.prod (R.prod Q)).map (fun p => decode (G (p.2.1,p.1),p.2.2)) =
      E.prod (R.map path)) :
    (P.prod Q).map (fun p => decode (F p.1,p.2)) = E.prod (R.map path) := by
  sorry
