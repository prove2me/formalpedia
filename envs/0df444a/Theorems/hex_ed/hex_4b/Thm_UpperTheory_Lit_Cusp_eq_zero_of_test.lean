-- Prove2me | Theorems.hex_ed.hex_4b.Thm_UpperTheory_Lit_Cusp_eq_zero_of_test
-- name    : UpperTheory.Lit.Cusp.eq_zero_of_test
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:13:25.929306+00:00
-- url     : https://prove2.me/theorems/ed4b031f-b799-595c-8bb9-0920a98a3bcc
-- title:
--   Cusp: eq zero of test
-- statement:
--   The Cusp construction uses the eq zero of test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/EqZeroOfTest.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/EqZeroOfTest.lean#L7-L37

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_03.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_EqZeroOfTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter UpperTheory.Lit.Cusp
open scoped Topology

theorem UpperTheory.Lit.Cusp.eq_zero_of_test :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (F : G → ℂ), Continuous F →
      (∀ ψ : G → ℂ, Continuous ψ → HasCompactSupport ψ → ∫ y, ψ y⁻¹ * F y ∂μ = 0) → ∀ y, F y = 0 := by sorry
