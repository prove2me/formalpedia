-- Prove2me | Theorems.hex_ea.hex_c6.Thm_PositivityTheory_ThK_SplitLoc_shells_left
-- name    : PositivityTheory.ThK.SplitLoc.shells_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:08:33.568478+00:00
-- url     : https://prove2.me/theorems/eac6b29d-6033-57b5-a6e0-1e7283b0362c
-- title:
--   Split Loc: shells left
-- statement:
--   The Split Loc construction uses the shells left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L273-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L273-L283

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k] {a : ℕ}

theorem PositivityTheory.ThK.SplitLoc.shells_left (μ : Measure (GL (Fin a) k)) [μ.IsHaarMeasure] {ϖ : kˣ} (hϖ : IsUnif ϖ) {ν : kˣ →* ℂˣ} {e : ℕ}
    (hν : ¬ IsUnram ν) (he : CondLE ϖ e ν) (z : ℂ) {φ : Matrix (Fin a) (Fin a) k → ℂ}
    (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k)) :
    (Function.support fun m : {m : Fin a → ℤ // Antitone m} => ∫ g in cell k (Fin a) ϖ m.1, zint ν z φ g ∂μ).Finite ∧
      (μ.real (KO k (Fin a)) : ℂ) * shellSum μ ϖ ν z φ = ∫ g, ∫ x in KO k (Fin a), zint ν z φ (x * g) ∂μ ∂μ := by sorry
