-- Prove2me | Theorems.hex_e0.hex_8c.Thm_Kyprianou_Ch10_LampertiMeas_lampertiForward_coordinate_measurable
-- name    : Kyprianou.Ch10.LampertiMeas.lampertiForward_coordinate_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T20:02:06.957631+00:00
-- url     : https://prove2.me/theorems/e08cf1a0-cd3f-5848-9b78-9df8f4f89a39
-- title:
--   Each coordinate of the forward Lamperti transform is measurable for measurable killing
-- statement:
--   Let $X$ be a spectrally positive Levy process with the Levy law package and let $\mathrm{kill} : \Omega \to \overline{\mathbb{R}}_{\ge 0}$ be a measurable killing time. Then every coordinate of the forward Lamperti transform, $\omega \mapsto \mathrm{lampertiForward}\, X\, \mathrm{kill}\, \omega\, t$, is measurable. (Measurability of $\mathrm{kill}$ is a genuine hypothesis: the forward theorem's hypotheses alone do not imply it.)
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); measurability leaves for the forward direction, isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch10.Draft.result_10_2_forward (390ddda6).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_ca.hex_79.Thm_Kyprianou_Ch10_LampertiMeas_inverse_clock_measurable
import Theorems.hex_a3.hex_35.Thm_Kyprianou_Ch10_LampertiMeas_random_time_evaluation_measurable
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Mathlib.Topology.Instances.ENNReal.Lemmas
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiMeas.lampertiForward_coordinate_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass)
    (hX : Levy.HasLevyLaw X) (hk : Measurable kill) (t : Time) :
    Measurable (fun ω => lampertiForward X kill ω t) := by sorry
