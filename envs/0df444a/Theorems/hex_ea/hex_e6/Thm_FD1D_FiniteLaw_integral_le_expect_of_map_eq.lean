-- Prove2me | Theorems.hex_ea.hex_e6.Thm_FD1D_FiniteLaw_integral_le_expect_of_map_eq
-- name    : FD1D.FiniteLaw.integral_le_expect_of_map_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:57.81493+00:00
-- url     : https://prove2.me/theorems/eae64e9b-1e88-408a-a3ac-51274ea4a9f6
-- title:
--   Finite Law: integral le expect of map eq
-- statement:
--   A generic pushforward bridge.  If `X` has finite law `μ`, then any integrable
--   random cost bounded by a state observable has expectation bounded by the
--   corresponding `FiniteLaw.expect`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L87-L109
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L87-L109

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open FD1D.FiniteLaw
variable {α β Ω : Type*} [Fintype α]

theorem FD1D.FiniteLaw.integral_le_expect_of_map_eq
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace Ω]
    (P : Measure Ω) (μ : FiniteLaw α)
    (X : Ω → α) (cost : Ω → ℝ) (bound : α → ℝ)
    (hX : AEMeasurable X P)
    (hcost : Integrable cost P)
    (hpoint : ∀ᵐ ω ∂P, cost ω ≤ bound (X ω))
    (hmap : Measure.map X P = μ.toMeasure) :
    ∫ ω, cost ω ∂P ≤ μ.expect bound := by sorry
