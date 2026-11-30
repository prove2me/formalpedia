-- Prove2me | Theorems.hex_e3.hex_8f.Thm_FD1D_FiniteLaw_toMeasure_real_singleton
-- name    : FD1D.FiniteLaw.toMeasure_real_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:33:41.854053+00:00
-- url     : https://prove2.me/theorems/e38f7ebf-4ca9-4e8a-af7c-28d77bdf3c9a
-- title:
--   Finite Law: to Measure real singleton
-- statement:
--   The Finite Law construction uses the to Measure real singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L61-L65
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L61-L65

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

theorem FD1D.FiniteLaw.toMeasure_real_singleton [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : FiniteLaw α) (x : α) :
    μ.toMeasure.real ({x} : Set α) = μ.mass x := by sorry
