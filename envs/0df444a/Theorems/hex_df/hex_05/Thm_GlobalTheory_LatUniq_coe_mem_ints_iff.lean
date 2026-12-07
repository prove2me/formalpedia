-- Prove2me | Theorems.hex_df.hex_05.Thm_GlobalTheory_LatUniq_coe_mem_ints_iff
-- name    : GlobalTheory.LatUniq.coe_mem_ints_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:57.543209+00:00
-- url     : https://prove2.me/theorems/df0598c3-14de-5b4d-a2b4-7b2e106c9361
-- title:
--   Lat Uniq: coe mem ints iff
-- statement:
--   The Lat Uniq construction uses the coe mem ints iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeTranslationInvariant.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeTranslationInvariant.lean#L13-L15

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_75.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicTemperedDistPoissonStatement
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_3e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeTranslationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LatUniq

theorem GlobalTheory.LatUniq.coe_mem_ints_iff {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (k : F) :
    (k : v.adicCompletion F) ∈ v.adicCompletionIntegers F ↔ v.valuation F k ≤ 1 := by sorry
