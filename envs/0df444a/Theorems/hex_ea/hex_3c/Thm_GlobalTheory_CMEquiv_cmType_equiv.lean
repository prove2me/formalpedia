-- Prove2me | Theorems.hex_ea.hex_3c.Thm_GlobalTheory_CMEquiv_cmType_equiv
-- name    : GlobalTheory.CMEquiv.cmType_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:05:29.763731+00:00
-- url     : https://prove2.me/theorems/ea3c0d8e-e324-597d-b996-7de75f2698e4
-- title:
--   CMEquiv: cm Type equiv
-- statement:
--   The CMEquiv construction uses the cm Type equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeRealEmbeddingEquiv.lean#L64-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeRealEmbeddingEquiv.lean#L64-L104

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeRealEmbeddingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
noncomputable section
open GlobalTheory GlobalTheory.CMEquiv
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CMEquiv.cmType_equiv (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ)
    (hφ : IsCMType φ) :
    ∃ (e : Fin (Module.finrank ℚ (FR E)) ≃ I) (e' : Fin (Module.finrank ℚ (FR E)) ≃ (FR E →+* ℝ)),
      ∀ j (x : FR E), ((e' j x : ℝ) : ℂ) = φ (e j) (x : E) := by sorry
