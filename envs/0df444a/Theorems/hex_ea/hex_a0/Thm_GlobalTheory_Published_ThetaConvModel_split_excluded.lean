-- Prove2me | Theorems.hex_ea.hex_a0.Thm_GlobalTheory_Published_ThetaConvModel_split_excluded
-- name    : GlobalTheory.Published.ThetaConvModel.split_excluded
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:33:34.2652+00:00
-- url     : https://prove2.me/theorems/eaa09d89-0df8-5876-ae49-b57382a69dfa
-- title:
--   Theta Conv Model: split excluded
-- statement:
--   The Theta Conv Model construction uses the split excluded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsSchwartz.lean#L107-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsSchwartz.lean#L107-L111

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSchwartzAOfIsSchwartzBruhat
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_fe.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsSchwartz_4574905ec869e469
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos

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

theorem GlobalTheory.Published.ThetaConvModel.split_excluded (D : D7) (k n : ℕ) (hk : 1 ≤ k) (h : k ≤ n) : ¬ (Formalism.MainNotions.SchurIrreducible.wittIdx (dblSp (pos D k)) = 0 ∨
    n + Formalism.MainNotions.SchurIrreducible.wittIdx (dblSp (pos D k)) < (dblSp (pos D k)).rank) := by sorry
