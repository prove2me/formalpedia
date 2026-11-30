-- Prove2me | Theorems.hex_dc.hex_9f.Thm_GlobalTheory_ShiftBasis_mem_quotLattice_iff
-- name    : GlobalTheory.ShiftBasis.mem_quotLattice_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:06:45.39698+00:00
-- url     : https://prove2.me/theorems/dc9f8c76-dbd4-4857-b800-4a34b41a2ba2
-- title:
--   Shift Basis: mem quot Lattice iff
-- statement:
--   The Shift Basis construction uses the mem quot Lattice iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrDeterminantProductOrders.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrDeterminantProductOrders.lean#L11-L27

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ShiftBasis
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C] {Λ : Type} [CommRing Λ] {h : ℕ}

theorem GlobalTheory.ShiftBasis.mem_quotLattice_iff (ρ : Λ → Matrix (Fin h) (Fin h) O) (τ : Λ →+* O) (z : eig C ρ τ) :
    z ∈ quotLattice C ρ τ ↔ (z : Fin h → C) ∈ eigPart C ρ τ ⊤ := by sorry
