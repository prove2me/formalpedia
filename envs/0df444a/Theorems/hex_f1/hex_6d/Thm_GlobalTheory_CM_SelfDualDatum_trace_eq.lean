-- Prove2me | Theorems.hex_f1.hex_6d.Thm_GlobalTheory_CM_SelfDualDatum_trace_eq
-- name    : GlobalTheory.CM.SelfDualDatum.trace_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:34:55.240993+00:00
-- url     : https://prove2.me/theorems/f16de42d-58a8-5474-935a-b6e0e652b24e
-- title:
--   Self Dual Datum: trace eq
-- statement:
--   The Self Dual Datum construction uses the trace eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/FinrankInt.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/FinrankInt.lean#L24-L42

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_67.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FinrankInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.SelfDualDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CM.SelfDualDatum.trace_eq (H : Host E) {g : ℕ} {ty : Fin g → (E →+* ℂ)} (hty : IsTypeFn H 1 0 ty) (a : E) :
    ((Algebra.trace ℚ E a : ℚ) : ℝ) = 2 * (∑ i, ty i a).re := by sorry
