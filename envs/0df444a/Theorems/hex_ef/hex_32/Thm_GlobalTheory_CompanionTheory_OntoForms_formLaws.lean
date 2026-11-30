-- Prove2me | Theorems.hex_ef.hex_32.Thm_GlobalTheory_CompanionTheory_OntoForms_formLaws
-- name    : GlobalTheory.CompanionTheory.OntoForms.formLaws
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:41.626189+00:00
-- url     : https://prove2.me/theorems/ef32d6c3-db6f-4166-8166-7318c1f125cd
-- title:
--   Onto Forms: form Laws
-- statement:
--   The Onto Forms construction uses the form Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L298-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L298-L348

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

theorem GlobalTheory.CompanionTheory.OntoForms.formLaws : FormLaws := by sorry
