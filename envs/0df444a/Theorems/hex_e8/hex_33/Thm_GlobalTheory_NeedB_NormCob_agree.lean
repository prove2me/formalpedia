-- Prove2me | Theorems.hex_e8.hex_33.Thm_GlobalTheory_NeedB_NormCob_agree
-- name    : GlobalTheory.NeedB.NormCob.agree
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:50.648659+00:00
-- url     : https://prove2.me/theorems/e833e7a1-3a23-5942-91a5-145aa8de5f5d
-- title:
--   Norm Cob: agree
-- statement:
--   The Norm Cob construction uses the agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCarryCocycleCoboundaryOfNorms.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCarryCocycleCoboundaryOfNorms.lean#L45-L52

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
import Definitions.hex_28.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCarryCocycleCoboundaryOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open scoped IntermediateField
open GlobalTheory GlobalTheory.NeedB GlobalTheory.NeedB.NormCob
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.NeedB.NormCob.agree {β : Ω} {g g' : Ω ≃ₐ[K] Ω} (h : g β = g' β) (x : K⟮β⟯) : g x = g' x := by sorry
