-- Prove2me | Theorems.hex_e2.hex_29.Thm_Kyprianou_Ch10_Grey_grey_actual_extinction_probability_formula
-- name    : Kyprianou.Ch10.Grey.grey_actual_extinction_probability_formula
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:09:19.613293+00:00
-- url     : https://prove2.me/theorems/e229101a-65df-5160-87ed-cb6e2bb3a3bf
-- title:
--   The actual Grey extinction probability is exponential in the largest root
-- statement:
--   Use the integer-time supremum of zero-population probabilities. The root barrier gives the upper bound, and finite reciprocal time to every level above the root gives the matching lower bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability MechanismGrows GreyAtInfinity inversePositiveMechanism)

theorem Kyprianou.Ch10.Grey.grey_actual_extinction_probability_formula {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y)
    (hY : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (hg : MechanismGrows T) (hG : GreyAtInfinity T) (x : Time) :
    extinctionProbability Y x =
      Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass)) := by sorry
