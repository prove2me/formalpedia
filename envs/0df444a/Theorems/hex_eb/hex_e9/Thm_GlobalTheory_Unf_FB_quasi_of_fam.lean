-- Prove2me | Theorems.hex_eb.hex_e9.Thm_GlobalTheory_Unf_FB_quasi_of_fam
-- name    : GlobalTheory.Unf.FB.quasi_of_fam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:54:31.255493+00:00
-- url     : https://prove2.me/theorems/ebe92fbd-5a59-5f1a-aea0-6e8af9014253
-- title:
--   FB: quasi of fam
-- statement:
--   The FB construction uses the quasi of fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/QuasiOfFam.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/QuasiOfFam.lean#L59-L60

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QuasiOfFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ}
variable {J : JacLev D (σ + 1)} {B : BesLev D σ} (s : StepFB ψ J B)

theorem GlobalTheory.Unf.FB.quasi_of_fam {S L : HSp D} {Y : GA D S → WO S L → ℂ} (hY : IsQuasiFam ψ S L Y) (h : GA D S) : Quasi ψ S L (Y h) := by sorry
