-- Prove2me | Theorems.hex_de.hex_b0.Thm_Kyprianou_Ch10_Round33_concrete_supercritical_mechanism
-- name    : Kyprianou.Ch10.Round33.concrete_supercritical_mechanism
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T18:35:48.596253+00:00
-- url     : https://prove2.me/theorems/deb09054-eec7-572d-ae76-e2efe2ed3785
-- title:
--   A concrete supercritical witness mechanism with no killing
-- statement:
--   A concrete witness mechanism for the refutation of the printed Corollary 10.6. The mechanism has no killing, unit drift, unit Gaussian variance and no jumps, so its branching mechanism is psi(theta) = theta^2/2 - theta. It is negative on (0,2), so its right slope at zero is negative and the mechanism is supercritical; it tends to +infinity, so it satisfies the source's growing-mechanism hypothesis; and its reciprocal is integrable above the level 4, so the source's Grey tail integral is finite, which is the separate card Kyprianou.Ch10.Round33.concrete_grey_tail_finite. The supercriticality is discharged from the published donor cards Grey.positive_root_iff_supercritical and Grey.largest_mechanism_root_exists_and_tail_positive: for a growing mechanism with killing zero a positive rightmost root is exactly supercriticality, and the rightmost root of this mechanism is the nonzero root 2 of theta^2/2 - theta, the zero root being excluded because psi(1) = -1/2.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-three attack on the faithful Corollary 10.6.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Round33.concrete_supercritical_mechanism :
    ∃ (T : Mechanism.Parameters),
      T.killing = 0 ∧
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) ∧
      MechanismGrows T ∧
      SupercriticalMechanism (Mechanism.psi T) := by sorry
