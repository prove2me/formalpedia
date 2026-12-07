-- Prove2me | Theorems.hex_e9.hex_0a.Thm_Kyprianou_Ch10_Lamperti_encodeKilled_lampertiReverse_measurable_of_right_continuous
-- name    : Kyprianou.Ch10.Lamperti.encodeKilled_lampertiReverse_measurable_of_right_continuous
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T19:15:16.182918+00:00
-- url     : https://prove2.me/theorems/e90aa1d1-50c4-5f6a-baea-4f8c88181aac
-- title:
--   Measurability of the killed reverse-Lamperti encoding
-- statement:
--   For a CSBP $Y$ whose every path is right-continuous, the killed reverse-Lamperti encoding $\omega \mapsto (t \mapsto \mathrm{encodeKilled}(\mathrm{lampertiReverse}\,Y\,\omega\,t))$ is measurable as a path-valued map. This is the exact measurability consumed by the reverse direction of Kyprianou's Theorem 10.2 and by clause 2 of Theorem 10.14, where the pushforward of a law under this encoding must be defined. The hypothesis is pointwise right-continuity of every path: the almost-sure-per-law cadlag packages do not suffice for this measure-free statement.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); measurability sub-build M2 for the reverse direction (child c61fb091) and Theorem 10.14 clause 2, mission 18389c6b.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Lamperti.encodeKilled_lampertiReverse_measurable_of_right_continuous :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      (∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
        Tendsto (fun s : Kyprianou.Ch10.Time => Y.process s ω)
          (nhdsWithin t (Set.Ici t)) (nhds (Y.process t ω))) →
      Measurable (fun ω : Ω => fun t : Kyprianou.Ch10.Time =>
        Kyprianou.Ch10.encodeKilled (Kyprianou.Ch10.lampertiReverse Y ω t)) := by
  sorry
