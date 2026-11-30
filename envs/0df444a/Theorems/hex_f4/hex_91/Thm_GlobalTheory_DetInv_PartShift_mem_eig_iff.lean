-- Prove2me | Theorems.hex_f4.hex_91.Thm_GlobalTheory_DetInv_PartShift_mem_eig_iff
-- name    : GlobalTheory.DetInv.PartShift.mem_eig_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:50:48.342935+00:00
-- url     : https://prove2.me/theorems/f4912bf0-eb5e-4251-98ce-41ec6ca20524
-- title:
--   Part Shift: mem eig iff
-- statement:
--   The Part Shift construction uses the mem eig iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfInverse.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfInverse.lean#L63-L66

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}

theorem GlobalTheory.DetInv.PartShift.mem_eig_iff {n : ℕ} {Δ : Type} [CommRing Δ] (ρ₀ : Δ → Matrix (Fin n) (Fin n) O)
    (σ : Δ →+* O) (v : Fin n → C) :
    v ∈ eig C ρ₀ σ ↔ ∀ a, (ρ₀ a).map (algebraMap O C) *ᵥ v = algebraMap O C (σ a) • v := by sorry
