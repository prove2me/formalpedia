-- Prove2me | Theorems.hex_fb.hex_b6.Thm_Kyprianou_Ch10_LampertiRepair_measurable_disjoint_start_fibres
-- name    : Kyprianou.Ch10.LampertiRepair.measurable_disjoint_start_fibres
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:05:21.85764+00:00
-- url     : https://prove2.me/theorems/fbb6697f-5f58-5d51-93a0-1baa83b7441b
-- title:
--   The disjoint union of starting laws admits measurable inclusion and readout maps
-- statement:
--   Each start fibre embeds measurably and coordinate maps assemble without assuming measurable dependence on the start.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.MeasurableSpace.Embedding

open MeasureTheory Set Function
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.measurable_disjoint_start_fibres {ι D V : Type*} [MeasurableSpace D] [MeasurableSpace V]
    (F : ι → D → V) :
    (∀ i, MeasurableEmbedding (@Sigma.mk ι (fun _ => D) i)) ∧
    ((∀ i, Measurable (F i)) → Measurable (fun z : Sigma (fun _ : ι => D) => F z.1 z.2)) := by sorry
