-- Prove2me | Theorems.hex_ec.hex_d9.Thm_Noba2018_Periodic_Bridges_primitiveJumpLipschitzBand
-- name    : Noba2018.Periodic.Bridges.primitiveJumpLipschitzBand
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:43:54.019694+00:00
-- url     : https://prove2.me/theorems/ecd96785-2c0a-5b32-909a-75cb5eac4cf3
-- title:
--   Local Lipschitz domination for the primitive jump integrand
-- statement:
--   Small marks use the quadratic derivative envelope; large marks use primitive Lipschitz continuity across zero.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Set Filter AvramDividend.Classical
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.primitiveJumpLipschitzBand (A U : ℝ → ℝ) (l u δ C₀ : ℝ)
    (hl : 0 < l) (hlu : l ≤ u) (hδ : 0 < δ) (hδl : δ < l) (hδ1 : δ ≤ 1) (hC₀ : 0 ≤ C₀)
    (K N : ℝ≥0)
    (hUL : LipschitzOnWith K U (Iic u)) (hAL : LipschitzOnWith N A (Icc l u))
    (hU : ∀ t > 0, HasDerivAt U (A t) t)
    (hA : ∀ t > 0, HasDerivAt A (deriv A t) t)
    (hEnv : ∀ t ∈ Icc l u, ∀ z < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand A t z‖ ≤ C₀*min 1 (z^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z < 0, LipschitzOnWith (Real.nnabs (C*min 1 (z^2)))
      (fun t => SpectrallyNegativeLevy.generatorIntegrand U t z) (Icc l u) := by sorry
