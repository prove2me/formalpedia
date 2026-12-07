-- Prove2me | Theorems.hex_e5.hex_95.Thm_Kyprianou_Ch10_LampertiRepair_whole_stopped_law_restoration_congruence
-- name    : Kyprianou.Ch10.LampertiRepair.whole_stopped_law_restoration_congruence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:38:33.115586+00:00
-- url     : https://prove2.me/theorems/e5954132-017d-50e1-bad9-2a74fc6e5fb8
-- title:
--   A common stopped path law is preserved by adding the same independent continuation
-- statement:
--   First map the two path laws, take products with the same fresh measure, then apply the same measurable decoder.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.whole_stopped_law_restoration_congruence {Ω D E F V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace V]
    (P : Measure Ω) (R : Measure D) (Q : Measure F)
    [SFinite P] [SFinite R] [SFinite Q]
    (p : Ω → E) (r : D → E) (decode : E × F → V)
    (hp : Measurable p) (hr : Measurable r) (hd : Measurable decode)
    (hLaw : P.map p = R.map r) :
    (P.prod Q).map (fun u => decode (p u.1,u.2)) =
    (R.prod Q).map (fun u => decode (r u.1,u.2)) := by sorry
