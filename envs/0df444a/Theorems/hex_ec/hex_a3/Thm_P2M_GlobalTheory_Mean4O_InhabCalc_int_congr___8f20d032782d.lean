-- Prove2me | Theorems.hex_ec.hex_a3.Thm_P2M_GlobalTheory_Mean4O_InhabCalc_int_congr___8f20d032782d
-- name    : P2M_GlobalTheory_Mean4O_InhabCalc_int_congr___8f20d032782d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:27.302434+00:00
-- url     : https://prove2.me/theorems/eca3c70b-2cac-5540-a4ce-27b42a00f567
-- title:
--   P2 M Global Theory Mean4 O Inhab Calc int congr   8f20d032782d: P2 M Global Theory Mean4 O Inhab Calc int congr   8f20d032782d
-- statement:
--   The P2 M Global Theory Mean4 O Inhab Calc int congr   8f20d032782d construction uses the P2 M Global Theory Mean4 O Inhab Calc int congr   8f20d032782d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassPotential.lean#L462-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassPotential.lean#L462-L464

import Mathlib
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Definitions.hex_a9.hex_bc.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProdProofB
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InhabCalc
variable {e : ℕ} (M : Man e)
variable {I : Type} [Fintype I] (P : I → M.Pot)
variable (hP : ∀ i σ, IsPotential (M.A σ) (P i σ))

theorem P2M_GlobalTheory_Mean4O_InhabCalc_int_congr___8f20d032782d {Q' Q : Fin e → M.Pot} (h : ∀ i σ, (Q' i σ).φ = (Q i σ).φ) (u : M.Fun) :
    M.int Q' u = M.int Q u := by sorry

alias «GlobalTheory».«Mean4O».«InhabCalc».«int_congr_φ» := P2M_GlobalTheory_Mean4O_InhabCalc_int_congr___8f20d032782d
