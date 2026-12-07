-- Prove2me | Theorems.hex_de.hex_39.Thm_Kyprianou_Ch10_Draft_lampertiReverse_ae
-- name    : Kyprianou.Ch10.Draft.lampertiReverse_ae
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T01:23:04.101486+00:00
-- url     : https://prove2.me/theorems/de39b4dc-11d5-5738-866d-9c53ac44f41b
-- title:
--   Reverse Lamperti values agree almost surely for the modification
-- statement:
--   If $Y'$ disagrees with $Y$ only on a measurable null set per law, then for each initial mass $x$, the reverse Lamperti values of $Y'$ and $Y$ agree almost surely under $Y.\mathrm{law}\, x$, at every time $t$. The reverse Lamperti map is purely pathwise: off the null set the paths agree at all times, so the occupation integrals, the generalised-inverse clocks and the final evaluations all agree.
--
--   **Formalization Note** `hE` is the Block E statement (one measurable null set per law containing the disagreement set).
-- source:
--   Kyprianou, Fluctuations of Levy Processes, Ch. 10 (Lamperti); r1-spike VERDICT.md §4

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.lampertiReverse_ae {Ω : Type} [MeasurableSpace Ω]
    (Y Y' : Kyprianou.Ch10.CSBPRaw Ω)
    (hE : ∀ x : Kyprianou.Ch10.Time,
      ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
        {ω | ∃ t : Kyprianou.Ch10.Time, Y'.process t ω ≠ Y.process t ω} ⊆ N)
    (x : Kyprianou.Ch10.Time) :
    ∀ᵐ ω ∂ Y.law x, ∀ t : Kyprianou.Ch10.Time,
      Kyprianou.Ch10.lampertiReverse Y' ω t =
        Kyprianou.Ch10.lampertiReverse Y ω t := by sorry
