-- Prove2me | Theorems.hex_fe.hex_a3.Thm_GlobalTheory_EtC_MonoEpi_mono_iff_inj
-- name    : GlobalTheory.EtC.MonoEpi.mono_iff_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:40.370581+00:00
-- url     : https://prove2.me/theorems/fea3c306-4136-5cfe-932b-72cdcd2c0809
-- title:
--   Mono Epi: mono iff inj
-- statement:
--   The Mono Epi construction uses the mono iff inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigEtaleModuleSheafMonoEpiIffSections.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigEtaleModuleSheafMonoEpiIffSections.lean#L19-L31

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MonoEpi
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.MonoEpi.mono_iff_inj {F G : Shv R} (φ : F ⟶ G) :
    Mono φ ↔ ∀ U, Function.Injective (Sec.map φ (U := U)) := by sorry
