-- Prove2me | Theorems.hex_fc.hex_ca.Thm_GlobalTheory_ArchJointCont_continuous_of_weak
-- name    : GlobalTheory.ArchJointCont.continuous_of_weak
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:41.08331+00:00
-- url     : https://prove2.me/theorems/fcca2d62-1bc5-5a28-8145-f6ac899b081a
-- title:
--   Arch Joint Cont: continuous of weak
-- statement:
--   The Arch Joint Cont construction uses the continuous of weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilLineGoodModelAction.lean#L17-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilLineGoodModelAction.lean#L17-L53

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelPolynomial
import Definitions.hex_84.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOfTensEq
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSmulSemi
import Definitions.hex_14.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM Filter Topology
open scoped SchwartzMap GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchJointCont

theorem GlobalTheory.ArchJointCont.continuous_of_weak {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ)) (h : ∀ T : 𝓢(V, ℂ) →L[ℂ] ℂ, Continuous fun f => T (A f)) : Continuous A := by sorry
