-- Prove2me | Theorems.hex_e1.hex_b1.Thm_GlobalTheory_CompanionTheory_OntoForms_smul_mem_relOm
-- name    : GlobalTheory.CompanionTheory.OntoForms.smul_mem_relOm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:44:21.134772+00:00
-- url     : https://prove2.me/theorems/e1b14c5e-330c-5aa5-9bc1-8136adbb42d0
-- title:
--   Onto Forms: smul mem rel Om
-- statement:
--   The Onto Forms construction uses the smul mem rel Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L248-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L248-L261

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {a : ℕ}

theorem GlobalTheory.CompanionTheory.OntoForms.smul_mem_relOm (I : Ideal A) {c : A} (hc : c ∈ I) (ω : Om K A a) :
    c • ω ∈ relOm K I a := by sorry
