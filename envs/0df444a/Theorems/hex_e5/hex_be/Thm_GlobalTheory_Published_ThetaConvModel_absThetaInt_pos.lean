-- Prove2me | Theorems.hex_e5.hex_be.Thm_GlobalTheory_Published_ThetaConvModel_absThetaInt_pos
-- name    : GlobalTheory.Published.ThetaConvModel.absThetaInt_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:32:37.896083+00:00
-- url     : https://prove2.me/theorems/e5be23be-f47c-5089-b73e-f07f8e2be75f
-- title:
--   Theta Conv Model: abs Theta Int pos
-- statement:
--   The Theta Conv Model construction uses the abs Theta Int pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsSchwartz.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsSchwartz.lean#L72-L74

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSchwartzAOfIsSchwartzBruhat
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_fe.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsSchwartz_4574905ec869e469
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.SiegelFormula GlobalTheory.SiegelFormula.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ThetaConvModel
variable {D : D7}

theorem GlobalTheory.Published.ThetaConvModel.absThetaInt_pos (V : HSp D) (ν : Measure (GA D V)) [ν.IsHaarMeasure] {n : ℕ} (φ : Mx D V.rank n → ℂ)
    (h : φ 0 ≠ 0) : 0 < absThetaInt V ν φ := by sorry
