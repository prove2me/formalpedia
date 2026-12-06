-- Prove2me | Theorems.hex_f7.hex_0c.Thm_GlobalTheory_TwoFacCore_units_mod
-- name    : GlobalTheory.TwoFacCore.units_mod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:17:50.473377+00:00
-- url     : https://prove2.me/theorems/f70c2f1f-6bf5-5fac-9674-3636263b8d64
-- title:
--   Two Fac Core: units mod
-- statement:
--   The Two Fac Core construction uses the units mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewCayleyInertPlaceStabilizer.lean#L161-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewCayleyInertPlaceStabilizer.lean#L161-L278

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversePreservingAdelicLatticeAtPlaceStatement
import Definitions.hex_37.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowIdempotentAdelicLatticeModPrimeStatement
import Definitions.hex_8f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceZeroAdeleUnitLatticeAtInertPlaceStatement
import Definitions.hex_a9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewCayleyInertPlaceStabilizer
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.TwoFacCore
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option maxHeartbeats 1000000

theorem GlobalTheory.TwoFacCore.units_mod {d : ℕ} (Λ : AddSubgroup (Fin d → AE F E)) (p : ℕ) (K Ki : Matrix (Fin d) (Fin d) (AE F E))
    (β b up um h : AE F E) (N₀ : ℕ) (hKK : K * Ki = 1) (hKiK : Ki * K = 1)
    (hK : ∀ z ∈ Λ, K *ᵥ z ∈ Λ) (hKi : ∀ z ∈ Λ, Ki *ᵥ z ∈ Λ)
    (hsc : ∀ z ∈ Λ, β • z ∈ Λ ∧ b • z ∈ Λ ∧ up • z ∈ Λ ∧ um • z ∈ Λ ∧ h • z ∈ Λ)
    (hb : ∀ z ∈ Λ, (β * b) • z = z) (hh : ∀ z ∈ Λ, (h + h) • z = z) (hp : ∀ z ∈ Λ, ((1 + β) * up) • z = z)
    (hm : ∀ z ∈ Λ, ((1 - β) * um) • z = z)
    (hD : ∀ z ∈ Λ, ∃ y ∈ Λ, ((K + Ki + 1 + 1) ^ (2 * (N₀ + 1))) *ᵥ z - ((K + Ki + 1 + 1) ^ (N₀ + 1)) *ᵥ z = p • y)
    (Y : Matrix (Fin d) (Fin d) (AE F E)) (hY : Y = β • (1 - (K + Ki + 1 + 1) ^ (N₀ + 1))) :
    (∀ z ∈ Λ, Y *ᵥ z ∈ Λ) ∧
    (∀ z ∈ Λ, ∃ y ∈ Λ, ∃ y' ∈ Λ, z = (1 + Y) *ᵥ y + p • y') ∧
    (∀ z ∈ Λ, ∃ y ∈ Λ, ∃ y' ∈ Λ, z = (1 - Y) *ᵥ y + p • y') ∧
    (∀ z ∈ Λ, ∃ y ∈ Λ, ∃ y' ∈ Λ, z = (1 + Y + K * (1 - Y)) *ᵥ y + p • y') := by sorry
