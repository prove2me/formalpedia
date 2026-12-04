-- Prove2me | Theorems.hex_ed.hex_54.Thm_GlobalTheory_CommProdAvg_main
-- name    : GlobalTheory.CommProdAvg.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:27:49.756436+00:00
-- url     : https://prove2.me/theorems/ed54587f-e304-59ef-847a-aab860d0ad2c
-- title:
--   Comm Prod Avg: main
-- statement:
--   The Comm Prod Avg construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactProductHaarPushforward.lean#L22-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactProductHaarPushforward.lean#L22-L59

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_03.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactProductHaarPushforward
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.OpTrace GlobalTheory.LeviFactor
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible IsIrredSubrep)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CommProdAvg

theorem GlobalTheory.CommProdAvg.main (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (A B C : Subgroup G) (hA : IsCompact (A : Set G)) (hB : IsCompact (B : Set G))
    (hC : IsCompact (C : Set G)) (hAC : A ≤ C) (hBC : B ≤ C)
    (hcomm : ∀ x ∈ A, ∀ y ∈ B, Commute x y) (hsurj : ∀ z ∈ C, ∃ x ∈ A, ∃ y ∈ B, z = x * y)
    (μB : Measure B) (μC : Measure C) (hμB : μB.IsHaarMeasure) (hμBp : IsProbabilityMeasure μB)
    (hμC : μC.IsHaarMeasure) (hμCp : IsProbabilityMeasure μC)
    (φ : G → ℝ) (hφ : ContinuousOn φ C) (hinv : ∀ x ∈ A, ∀ y ∈ B, φ (x * y) = φ y) :
    ∫ z : C, φ z ∂μC = ∫ y : B, φ y ∂μB := by sorry
