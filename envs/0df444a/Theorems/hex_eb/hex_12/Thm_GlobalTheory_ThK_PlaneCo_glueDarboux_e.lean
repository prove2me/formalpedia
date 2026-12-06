-- Prove2me | Theorems.hex_eb.hex_12.Thm_GlobalTheory_ThK_PlaneCo_glueDarboux_e
-- name    : GlobalTheory.ThK.PlaneCo.glueDarboux_e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:54:51.013433+00:00
-- url     : https://prove2.me/theorems/eb12d8bd-adb6-5cd2-8a74-c123fc4887fb
-- title:
--   Plane Co: glue Darboux e
-- statement:
--   The Plane Co construction uses the glue Darboux e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacGlueIndicator.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacGlueIndicator.lean#L43-L47

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {R : Type} [CommRing R] {κ κ' κ₁ : Type} [Fintype κ] [Fintype κ'] [Fintype κ₁]

theorem GlobalTheory.ThK.PlaneCo.glueDarboux_e {V V₁ : Type} [AddCommGroup V] [Module R V] [AddCommGroup V₁] [Module R V₁] {Bf : V → V → R}
    {B₁ : V₁ → V₁ → R} (d₁ : Darboux B₁ κ₁) (eq : κ ≃ κ' ⊕ κ₁) (T : V ≃ₗ[R] ((κ' → R) × (κ' → R)) × V₁)
    (hB : ∀ w w', Bf w w' = (T w).1.1 ⬝ᵥ (T w').1.2 - (T w').1.1 ⬝ᵥ (T w).1.2 + B₁ (T w).2 (T w').2) (w : V) :
    (glueDarboux d₁ eq T hB).e w = (glue eq (T w).1.1 (d₁.e (T w).2).1, glue eq (T w).1.2 (d₁.e (T w).2).2) := by sorry
