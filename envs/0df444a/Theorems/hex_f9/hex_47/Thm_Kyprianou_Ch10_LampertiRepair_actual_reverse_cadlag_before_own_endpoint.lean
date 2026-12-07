-- Prove2me | Theorems.hex_f9.hex_47.Thm_Kyprianou_Ch10_LampertiRepair_actual_reverse_cadlag_before_own_endpoint
-- name    : Kyprianou.Ch10.LampertiRepair.actual_reverse_cadlag_before_own_endpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:48:02.862525+00:00
-- url     : https://prove2.me/theorems/f94741d9-ef98-5447-8946-6bb7f37ba953
-- title:
--   One-sided regularity of the actual reverse process before its terminal clock
-- statement:
--   At a genuine live inverse, exact finite positive bands give the physical one-sided limits and correct jump signs.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_reverse_cadlag_before_own_endpoint {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x)
    (hAbs : ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t →
      (Y.process s w = 0 ∨ Y.process s w = ⊤) → Y.process t w = Y.process s w) :
    let A (w : Ω) := Clock.occupation Y.process w
    let e (w : Ω) := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
    let L (w : Ω) := if e w = ⊤ then Progeny.total Y.process w else A w (e w).toNNReal
    ∀ᵐ w ∂Y.law x,
      let V (t : Time) := (Y.process (Clock.inverse (A w) (t : Mass)).toNNReal w).toReal
      (∀ t : Time, (t : Mass) < L w → ContinuousWithinAt V (Ici t) t) ∧
        ∃ Vleft : Time → ℝ,
          ∀ t : Time, 0 < t → (t : Mass) < L w →
            Tendsto V (𝓝[<] t) (𝓝 (Vleft t)) ∧ Vleft t ≤ V t := by
  sorry
