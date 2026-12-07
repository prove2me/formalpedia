-- Prove2me | Theorems.hex_dc.hex_43.Thm_Kyprianou_Ch10_Draft_result_10_8_v3
-- name    : Kyprianou.Ch10.Draft.result_10_8_v3
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T13:26:49.532416+00:00
-- url     : https://prove2.me/theorems/dc433dda-dc70-5ca9-8103-5a66c4051824
-- title:
--   Third revision of the Corollary 10.8 obligation: the published Proved content
-- statement:
--   Corollary 10.8 of Kyprianou (2006), Chapter 10, third revision: the published Proved content of the corollary, in the extinction reading of the event. The second revision (Kyprianou.Ch10.result_10_8_v2, b9067d0f) also asks for the ratio of the scale function at a - x and at a for the law of the bounded supremum of the population, and that ratio is refuted: Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample (638c15b7, Proved) shows that for deterministic populations x exp(-t) the constant scale has the right Laplace transform, that raising the value at one point preserves that transform but changes the ratio for initial mass one and barrier two, so that applying the claimed equality to both representatives is a contradiction. The scale function is determined only almost everywhere, so the ratio is not a well-defined quantity and the second revision can never be proved. This card therefore carries the Proved content: the probability of finite-time absorption at zero, under the law at time x, is the extended exponential of the rightmost root of the mechanism times x (Kyprianou.Ch10.Grey.grey_actual_extinction_probability_formula, e229101a), together with the dichotomy that some finite-time absorption probability below one occurs exactly when the mechanism is supercritical (Kyprianou.Ch10.result_10_6_v2, 1cd2826f). The bounded-supremum reading of the same corollary is carried by the residual card Kyprianou.Ch10.Draft.result_10_8_v3_bounded_supremum, which is open. Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.
-- source:
--   Kyprianou (2006), Chapter 10; round nineteen third revision of the Corollary 10.8 obligation and second revision of the reverse coupled construction

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability MechanismGrows GreyAtInfinity)

theorem Kyprianou.Ch10.Draft.result_10_8_v3 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      (∀ x : Time, 0 < x →
        Y.law x {ω | extinction Y ω < ⊤} =
          Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
      ((∃ x : Time, 0 < x ∧ Y.law x {ω | extinction Y ω < ⊤} < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → Y.law x {ω | extinction Y ω < ⊤} < 1) := by
  sorry
