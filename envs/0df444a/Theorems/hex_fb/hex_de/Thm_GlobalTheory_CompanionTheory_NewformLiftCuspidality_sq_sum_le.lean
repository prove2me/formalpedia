-- Prove2me | Theorems.hex_fb.hex_de.Thm_GlobalTheory_CompanionTheory_NewformLiftCuspidality_sq_sum_le
-- name    : GlobalTheory.CompanionTheory.NewformLiftCuspidality.sq_sum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:35.753256+00:00
-- url     : https://prove2.me/theorems/fbde49a6-0100-5471-a614-4d10f51cea26
-- title:
--   Newform Lift Cuspidality: sq sum le
-- statement:
--   The Newform Lift Cuspidality construction uses the sq sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspidality.lean#L306-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspidality.lean#L306-L324

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_ed.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspidality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftCuspidality
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.NewformLiftCuspidality.sq_sum_le (f : 𝔸[ℚ] → ℂ) (hf : Continuous f) (hp : ∀ (q : ℚ) x, f (algebraMap ℚ 𝔸[ℚ] q + x) = f x)
    (A : ℝ) (hA : ∀ x, ‖f x‖ ≤ A) :
    ∃ S : ℝ, HasSum (fun α : ℚ => ‖cf f α‖ ^ 2) S ∧ S ≤ A ^ 2 := by sorry
