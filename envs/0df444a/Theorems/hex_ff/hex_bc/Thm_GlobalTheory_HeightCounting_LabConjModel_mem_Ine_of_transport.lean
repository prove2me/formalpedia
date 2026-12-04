-- Prove2me | Theorems.hex_ff.hex_bc.Thm_GlobalTheory_HeightCounting_LabConjModel_mem_Ine_of_transport
-- name    : GlobalTheory.HeightCounting.LabConjModel.mem_Ine_of_transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:02.84775+00:00
-- url     : https://prove2.me/theorems/ffbcc90a-fb47-5448-851c-6adb37a3e07f
-- title:
--   Lab Conj Model: mem Ine of transport
-- statement:
--   The Lab Conj Model construction uses the mem Ine of transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPlacesOverOfIsConjPl.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPlacesOverOfIsConjPl.lean#L24-L35

import Mathlib
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LabConj
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LpUnrNegOneSpec
import Definitions.hex_f6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPlacesOverOfIsConjPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.LabConjModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host NumberField IsDedekindDomain Polynomial
open GlobalTheory.WeilDeligne Pointwise
variable {Ω : Type} [Field Ω]
variable {E : Type} [Field E] [NumberField E] [Algebra E Ω]

theorem GlobalTheory.HeightCounting.LabConjModel.mem_Ine_of_transport {A B : ValuationSubring Ω} (c : Ω ≃+* Ω) (hc : ∀ x, x ∈ A ↔ c x ∈ B) {t γ : G E Ω}
    (hγ : ∀ x, γ (c x) = c (t x)) (ht : t ∈ Ine (F := E) A) : γ ∈ Ine (F := E) B := by sorry
