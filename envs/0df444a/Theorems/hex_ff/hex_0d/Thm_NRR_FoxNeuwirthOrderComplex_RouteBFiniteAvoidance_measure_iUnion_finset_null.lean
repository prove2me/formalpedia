-- Prove2me | Theorems.hex_ff.hex_0d.Thm_NRR_FoxNeuwirthOrderComplex_RouteBFiniteAvoidance_measure_iUnion_finset_null
-- name    : NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance.measure_iUnion_finset_null
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:01:01.895446+00:00
-- url     : https://prove2.me/theorems/ff0d1860-bf32-4f9a-b448-6ff900fe3870
-- title:
--   Route BFinite Avoidance: measure i Union finset null
-- statement:
--   A finite union of sets of `μ`-measure zero has `μ`-measure zero.
--
--   The union is written over the subtype determined by the finite index set.  This
--   form avoids any decidability or enumeration choices in later applications.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFiniteAvoidance.lean#L37-L45
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFiniteAvoidance.lean#L37-L45

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Definitions.hex_fb.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFiniteAvoidance
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
open MeasureTheory
variable {E ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

theorem NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance.measure_iUnion_finset_null
    (μ : Measure E)
    (bad : ι → Set E)
    (indices : Finset ι)
    (hnull : ∀ i ∈ indices, μ (bad i) = 0) :
    μ (⋃ i : {i // i ∈ indices}, bad i.1) = 0 := by sorry
