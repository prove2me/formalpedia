-- Prove2me | Theorems.hex_dd.hex_39.Thm_GlobalTheory_LKLoc_mem_Kint_iff_integral_entries
-- name    : GlobalTheory.LKLoc.mem_Kint_iff_integral_entries
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:25:28.386823+00:00
-- url     : https://prove2.me/theorems/dd39d671-e5b9-55d8-84a2-7aa0e4018fc1
-- title:
--   LKLoc: mem Kint iff integral entries
-- statement:
--   The LKLoc construction uses the mem Kint iff integral entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKintIffIntegralEntries.lean#L13-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKintIffIntegralEntries.lean#L13-L46

import Mathlib
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
open GlobalTheory GlobalTheory.LKLoc

theorem GlobalTheory.LKLoc.mem_Kint_iff_integral_entries (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r : ℕ)
    (g : GL (Fin n) (Kn p K r)) :
    g ∈ Kint p K n r ↔ (∀ i j, (g : Matrix (Fin n) (Fin n) (Kn p K r)) i j ∈ intR p K r) ∧
      (∀ i j, ((g⁻¹ : GL (Fin n) (Kn p K r)) : Matrix (Fin n) (Fin n) (Kn p K r)) i j ∈ intR p K r) := by sorry
