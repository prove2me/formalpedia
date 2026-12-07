-- Prove2me | Theorems.hex_e6.hex_80.Thm_GlobalTheory_MixedModel_linRealised_levi
-- name    : GlobalTheory.MixedModel.linRealised_levi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:53:38.035799+00:00
-- url     : https://prove2.me/theorems/e680734b-f170-5c07-94e8-dc00efd89e5b
-- title:
--   Mixed Model: lin Realised levi
-- statement:
--   The Mixed Model construction uses the lin Realised levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinRealisedUnip.lean#L44-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinRealisedUnip.lean#L44-L68

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_6b.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinRealisedUnip
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicSvN
open scoped Matrix
open GlobalTheory GlobalTheory.MixedModel
variable {F : Type} [Field F] [NumberField F]
open scoped Classical
open GlobalTheory.AdelicSvNLevi

theorem GlobalTheory.MixedModel.linRealised_levi (ψ : AddChar (AF F) ℂ) {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ F)
    (hA : IsUnit A.det) : LinRealised ψ (Matrix.fromBlocks A 0 0 (A⁻¹)ᵀ) := by sorry
