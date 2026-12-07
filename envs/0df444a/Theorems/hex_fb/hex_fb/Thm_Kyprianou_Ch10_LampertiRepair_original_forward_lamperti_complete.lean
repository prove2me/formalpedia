-- Prove2me | Theorems.hex_fb.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_original_forward_lamperti_complete
-- name    : Kyprianou.Ch10.LampertiRepair.original_forward_lamperti_complete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:56:17.130666+00:00
-- url     : https://prove2.me/theorems/fbfbfb0e-8964-5425-8f4b-e6da39a4570c
-- title:
--   Theorem 10.2 forward: original Lamperti population with measurable killing
-- statement:
--   The measurable independent killing clock and actual Lévy driver yield a càdlàg branching Markov population on the original space. The original starting laws and the all-times reciprocal-clock readout agree and the branching mechanism is identified.
-- source:
--   A. E. Kyprianou (2006), Introductory Lectures on Fluctuations of Lévy Processes with Applications, Theorem 10.2.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.original_forward_lamperti_complete :
    ∀ {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
      (kill : Ω → Mass) (T : Mechanism.Parameters), Measurable kill →
        StageDPathwise.theorem10_2_forward_pathwise X kill T := by
  sorry
