-- Prove2me | Theorems.hex_fa.hex_a9.Thm_RefractedLevy2010_Bridges_liftFutureProductToSubtype
-- name    : RefractedLevy2010.Bridges.liftFutureProductToSubtype
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:45:19.63758+00:00
-- url     : https://prove2.me/theorems/faa95fb3-5c84-56bf-a033-d1b02a45c4bd
-- title:
--   Lift a future product law to a measurable subtype
-- statement:
--   Test measurable rectangles and express each subtype-measurable set as the preimage of an ambient measurable set.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set
noncomputable section

theorem RefractedLevy2010.Bridges.liftFutureProductToSubtype {Ω H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z]
    (P : Measure Ω) [IsFiniteMeasure P] (S : Set Z) (Q : Measure S) [IsFiniteMeasure Q]
    (B : Ω → H) (Y : Ω → S) (hB : Measurable B) (hY : Measurable Y)
    (hL : P.map (fun ω => (B ω,(Y ω).1)) =
      (P.map B).prod (Q.map (Subtype.val : S → Z))) :
    P.map (fun ω => (B ω,Y ω)) = (P.map B).prod Q  := by sorry
