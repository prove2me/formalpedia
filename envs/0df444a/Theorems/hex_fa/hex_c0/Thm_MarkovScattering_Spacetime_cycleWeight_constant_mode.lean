-- Prove2me | Theorems.hex_fa.hex_c0.Thm_MarkovScattering_Spacetime_cycleWeight_constant_mode
-- name    : MarkovScattering.Spacetime.cycleWeight_constant_mode
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:25:14.774667+00:00
-- url     : https://prove2.me/theorems/fac07033-7925-512e-a313-2eb66cd89107
-- title:
--   Constant eigenmode of the biased cycle
-- statement:
--   For every positive n and real tilt η, applying the unnormalized cycle operator to a constant function multiplies it by E(η).
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L66-L68

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

theorem MarkovScattering.Spacetime.cycleWeight_constant_mode :
  ∀ (n : ℕ) [inst : NeZero.{0} n] (η a : ℝ) (x : ZMod n),
    Eq.{1} (∑ y, HMul.hMul.{0, 0, 0} (MarkovScattering.Spacetime.cycleWeight n η x y) a)
      (HMul.hMul.{0, 0, 0} (MarkovScattering.Spacetime.cycleEnergy η) a) := by sorry
