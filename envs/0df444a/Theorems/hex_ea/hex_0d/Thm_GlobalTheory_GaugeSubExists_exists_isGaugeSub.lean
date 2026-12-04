-- Prove2me | Theorems.hex_ea.hex_0d.Thm_GlobalTheory_GaugeSubExists_exists_isGaugeSub
-- name    : GlobalTheory.GaugeSubExists.exists_isGaugeSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:46:32.273315+00:00
-- url     : https://prove2.me/theorems/ea0dbcf4-ac58-5de7-8afa-74ed19b05be6
-- title:
--   Gauge Sub Exists: exists is Gauge Sub
-- statement:
--   The Gauge Sub Exists construction uses the exists is Gauge Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra.lean#L175-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra.lean#L175-L208

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_5a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Filter Topology Metric Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubExists
open GlobalTheory.GaugeConst
variable {n : ℕ}

theorem GlobalTheory.GaugeSubExists.exists_isGaugeSub : ∀ (n : ℕ) (ε : Fin n → Bool) (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (d : ℕ) (E : Fin d → Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) → (∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) → (∀ X, (X ∈ A ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E)) → ∃ μ : Measure (Formalism.REAL.UJ ε), SigmaFinite μ ∧ IsGaugeSub {g | uMat g - 1 ∈ A} d μ := by sorry
