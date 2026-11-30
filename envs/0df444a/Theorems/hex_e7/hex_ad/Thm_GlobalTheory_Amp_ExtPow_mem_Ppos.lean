-- Prove2me | Theorems.hex_e7.hex_ad.Thm_GlobalTheory_Amp_ExtPow_mem_Ppos
-- name    : GlobalTheory.Amp.ExtPow.mem_Ppos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:28:18.279148+00:00
-- url     : https://prove2.me/theorems/e7adcb67-d6bd-4f93-b739-3a68f86612ac
-- title:
--   Ext Pow: mem Ppos
-- statement:
--   The Ext Pow construction uses the mem Ppos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramNumberMulLeadingMinorLeTwoPow.lean#L244-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramNumberMulLeadingMinorLeTwoPow.lean#L244-L262

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_83.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberMulLeadingMinorLeTwoPow
import Theorems.hex_3b.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_Hpk_conjT
import Theorems.hex_d8.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_Hpk_mulVec
import Theorems.hex_a8.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_UH
import Theorems.hex_5e.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_add_l
import Theorems.hex_db.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_add_r
import Theorems.hex_be.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_smul_l
import Theorems.hex_8c.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_smul_r
import Theorems.hex_16.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_sub_l
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_sub_r
import Theorems.hex_c0.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_zero_l
import Theorems.hex_4a.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_zero_r

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open ReciprocityTheory.ChartRestriction.DS.Xi.StepA (herm_add_l herm_add_r herm_sub_l herm_sub_r herm_smul_l herm_smul_r herm_zero_l herm_zero_r
  herm_UH Hpk_mulVec Hpk_conjT)
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.ExtPow

theorem GlobalTheory.Amp.ExtPow.mem_Ppos {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {γ x : Mat k r} {p : EuclideanSpace ℂ (Fin (2 * r + k + 1))}
    (hp : p ∈ Ppos k r z z' γ x) :
    Hpk k r *ᵥ p.ofLp = p.ofLp ∧ ∃ h y, x *ᵥ p.ofLp = h + y ∧ Low r y ∧
      (∀ a : Fin r, herm (Hpk k r) h (bvec (eI k r a)) = 0) ∧ herm (Hpk k r) h z' = 0 ∧
      (∀ a : Fin r, herm (Hpk k r) h (γ⁻¹ *ᵥ bvec (eI k r a)) = 0) ∧ herm (Hpk k r) h (γ⁻¹ *ᵥ z) = 0 := by sorry
