-- Prove2me | Theorems.hex_f8.hex_6a.Thm_GlobalTheory_Cusp_SmoothParam_continuous_of_iteratedFDeriv_zero
-- name    : GlobalTheory.Cusp.SmoothParam.continuous_of_iteratedFDeriv_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T21:06:32.057026+00:00
-- url     : https://prove2.me/theorems/f86a4e8b-a3bd-5e54-8105-b5fe276fc858
-- title:
--   Smooth Param: continuous of iterated FDeriv zero
-- statement:
--   The Smooth Param construction uses the continuous of iterated FDeriv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffConstantTermCocompactSmoothParameterFami.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffConstantTermCocompactSmoothParameterFami.lean#L84-L91

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffConstantTermCocompactSmoothParameterFami
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.SmoothParam
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ N : Subgroup G} [DiscreteTopology Γ] [LocallyCompactSpace N]
omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.Cusp.SmoothParam.continuous_of_iteratedFDeriv_zero {X : Type} [TopologicalSpace X] {k : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : X → (Fin k → ℝ) → E}
    (h : Continuous fun p : X × (Fin k → ℝ) => iteratedFDeriv ℝ 0 (H p.1) p.2) :
    Continuous fun p : X × (Fin k → ℝ) => H p.1 p.2 := by sorry
