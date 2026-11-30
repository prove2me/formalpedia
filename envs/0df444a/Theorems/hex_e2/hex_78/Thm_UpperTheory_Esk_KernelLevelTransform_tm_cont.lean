-- Prove2me | Theorems.hex_e2.hex_78.Thm_UpperTheory_Esk_KernelLevelTransform_tm_cont
-- name    : UpperTheory.Esk.KernelLevelTransform.tm_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:06:27.766491+00:00
-- url     : https://prove2.me/theorems/e278d2e5-2ac9-4479-ab63-d44b40a46fde
-- title:
--   Kernel Level Transform: tm cont
-- statement:
--   The Kernel Level Transform construction uses the tm cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L290-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L290-L297

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.KernelLevelTransform.tm_cont (hB : B1b) (k : I → ℕ) (ω : D.Om) (w : X I) (x : Gf) (g : GL (Fin 2) F) :
    Continuous fun z : X I => tm D k ω w (z, x) g := by sorry
