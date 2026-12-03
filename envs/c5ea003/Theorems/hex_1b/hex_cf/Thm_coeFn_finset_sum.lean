-- Prove2me | Theorems.hex_1b.hex_cf.Thm_coeFn_finset_sum
-- name    : coeFn_finset_sum
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-02T16:42:29.738808+00:00
-- url     : https://prove2.me/theorems/1bcf0bcf-708b-5aa0-a998-265393fe37cb
-- title:
--   coeFn finset sum
-- statement:
--   Theorem `coeFn_finset_sum` from the Lean 4 formalization of exchangeability and de Finetti's theorem; statement taken unchanged from the source library.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Independence.Kernel.IndepFun
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Definitions.hex_99.hex_0d.Def_Exchangeability_ConditionallyIID
import Definitions.hex_66.hex_ca.Def_Exchangeability_Contractability
import Definitions.hex_d8.hex_21.Def_Exchangeability_Core
import Definitions.hex_ef.hex_5a.Def_Exchangeability_Ergodic_InvariantSigma
import Definitions.hex_4c.hex_fe.Def_Exchangeability_Ergodic_KoopmanMeanErgodic
import Definitions.hex_db.hex_80.Def_Exchangeability_Ergodic_ProjectionLemmas
import Definitions.hex_c7.hex_81.Def_Exchangeability_Ergodic_ShiftInvariantRepresentatives
import Definitions.hex_56.hex_d8.Def_Exchangeability_Ergodic_ShiftInvariantSigma
import Definitions.hex_22.hex_73.Def_Exchangeability_PathSpace_CylinderHelpers
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift
import Definitions.hex_aa.hex_77.Def_Exchangeability_Probability_InfiniteProduct
import Definitions.hex_b9.hex_0f.Def_Exchangeability_Tail_TailSigma
import Definitions.hex_79.hex_90.Def_Exchangeability_Util_StrictMono

set_option autoImplicit true


open Filter MeasureTheory
open MeasureTheory Filter Topology ProbabilityTheory
open Exchangeability.Ergodic
open Exchangeability.PathSpace
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [MeasurableSpace α]
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'} {g : Ω' → Ω}

theorem coeFn_finset_sum
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ENNReal} {ι : Type*} (s : Finset ι) (F : ι → Lp E p μ) :
  ((s.sum F : Lp E p μ) : Ω → E) =ᵐ[μ] fun ω => s.sum (fun i => (F i : Ω → E) ω) := by sorry
