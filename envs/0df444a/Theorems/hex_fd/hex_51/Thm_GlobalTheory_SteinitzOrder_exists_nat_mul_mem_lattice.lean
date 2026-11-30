-- Prove2me | Theorems.hex_fd.hex_51.Thm_GlobalTheory_SteinitzOrder_exists_nat_mul_mem_lattice
-- name    : GlobalTheory.SteinitzOrder.exists_nat_mul_mem_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:11:09.877122+00:00
-- url     : https://prove2.me/theorems/fd51c89b-af95-55e4-a603-913604869954
-- title:
--   Steinitz Order: exists nat mul mem lattice
-- statement:
--   The Steinitz Order construction uses the exists nat mul mem lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderLatticeEqSteinitzFormCm.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderLatticeEqSteinitzFormCm.lean#L16-L29

import Mathlib
import Definitions.hex_d3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableRisingS
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_9e.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicCompactDensity_ExistsNatLocal
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderLatticeEqSteinitzFormCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SteinitzOrder
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.SteinitzOrder.exists_nat_mul_mem_lattice {c : Ideal (OF E)} (hc : c ≠ ⊥) (y : (Af E)ˣ) :
    ∃ m : ℕ, 0 < m ∧ ∀ b : 𝓞 E, (m : E) * (b : E) ∈ lattice c y := by sorry
