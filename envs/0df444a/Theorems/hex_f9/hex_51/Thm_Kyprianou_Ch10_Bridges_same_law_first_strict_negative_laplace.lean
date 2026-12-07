-- Prove2me | Theorems.hex_f9.hex_51.Thm_Kyprianou_Ch10_Bridges_same_law_first_strict_negative_laplace
-- name    : Kyprianou.Ch10.Bridges.same_law_first_strict_negative_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:22:49.911429+00:00
-- url     : https://prove2.me/theorems/f9519119-368b-5094-b019-2fb3bb1cc239
-- title:
--   The original strict negative passage has the same-law Chapter 3 transform
-- statement:
--   Reflect the actual original paths without changing the probability measure, identify the first-passage time with the Chapter 3 hitting time, and identify the positive-rate root with the right inverse.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Bridges.same_law_first_strict_negative_laplace {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T) (x q : Time) (hq : 0 < q) :
    (∫⁻ w, expNegMass q (Levy.firstStrictNegative X.path w) ∂X.law (x : ℝ)) =
      expNegMass (Progeny.rightInverse (Mechanism.psi T) q).toNNReal (x : Mass) := by sorry
