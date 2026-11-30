-- Prove2me | Theorems.hex_e4.hex_53.Thm_P2M_GlobalTheory_Amp_StabHaar_measurable_rEl__a8e32f0d7b55
-- name    : P2M_GlobalTheory_Amp_StabHaar_measurable_rEl__a8e32f0d7b55
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:19:37.040755+00:00
-- url     : https://prove2.me/theorems/e453ca18-988a-5289-a991-179f7b7b1184
-- title:
--   P2 M Global Theory Amp Stab Haar measurable r El  a8e32f0d7b55: P2 M Global Theory Amp Stab Haar measurable r El  a8e32f0d7b55
-- statement:
--   The P2 M Global Theory Amp Stab Haar measurable r El  a8e32f0d7b55 construction uses the P2 M Global Theory Amp Stab Haar measurable r El  a8e32f0d7b55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L445-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L445-L447

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}

theorem P2M_GlobalTheory_Amp_StabHaar_measurable_rEl__a8e32f0d7b55 (β : Fin r → ℕ) : Measurable fun q : (UTin β → ℂ) × PTop k r j =>
    (Matrix.of.symm (pTop k r j q.2 * uEmb k r (upperIn β q.1)) : Mt k r) := by sorry

alias «GlobalTheory».«Amp».«StabHaar».«measurable_rEl'» := P2M_GlobalTheory_Amp_StabHaar_measurable_rEl__a8e32f0d7b55
