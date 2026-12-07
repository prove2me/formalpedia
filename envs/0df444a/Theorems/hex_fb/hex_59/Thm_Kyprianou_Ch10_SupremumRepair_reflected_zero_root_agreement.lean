-- Prove2me | Theorems.hex_fb.hex_59.Thm_Kyprianou_Ch10_SupremumRepair_reflected_zero_root_agreement
-- name    : Kyprianou.Ch10.SupremumRepair.reflected_zero_root_agreement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:32:11.365241+00:00
-- url     : https://prove2.me/theorems/fb594b2c-6f3e-53fb-a91a-9b76cd582f05
-- title:
--   The reflected scale root is the rightmost branching root
-- statement:
--   Their nonnegative Laplace exponents coincide, and the recovered branching root has strictly positive exponent above it.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows IsScaleFunction)

theorem Kyprianou.Ch10.SupremumRepair.reflected_zero_root_agreement
    (T : Mechanism.Parameters) (hk : T.killing = 0) (hg : MechanismGrows T)
    (ψ : ℝ → ℝ) (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T θ.toNNReal)
    (hroot : PhiIsLargestRoot ψ 0) :
    ∃ r : Time, Progeny.rightmostRoot (Mechanism.psi T) = (r : Mass) ∧
      Phi ψ 0 = (r : ℝ) ∧ ∀ θ : ℝ, (r : ℝ) < θ → 0 < ψ θ := by sorry
