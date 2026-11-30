-- Prove2me | Theorems.hex_f2.hex_c0.Thm_GlobalTheory_CasimirLowest_casimir_on_vector
-- name    : GlobalTheory.CasimirLowest.casimir_on_vector
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:40:13.306137+00:00
-- url     : https://prove2.me/theorems/f2c06af1-3a1c-5c48-b4f3-0843f80d635a
-- title:
--   Casimir Lowest: casimir on vector
-- statement:
--   The Casimir Lowest construction uses the casimir on vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CasimirScalarOnModuleGeneratedKilledByLower.lean#L15-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CasimirScalarOnModuleGeneratedKilledByLower.lean#L15-L60

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_d4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirCentralAndOnHighestWeight
import Definitions.hex_65.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CasimirScalarOnModuleGeneratedKilledByLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CasimirLowest
open GlobalTheory.CasimirHighest

theorem GlobalTheory.CasimirLowest.casimir_on_vector {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {act : Mat p q →ₗ[ℂ] Module.End ℂ V} (h : IsLieAct act) (Λ : Ix p q → ℚ) (e : V)
    (hv : e ∈ hwSub act Λ) (hk : KilledByLower act e) :
    casimir act e = (((∑ a, Λ a ^ 2 + ∑ i : Fin p, Λ (Sum.inl i) * ((p : ℚ) - q - 1 - 2 * (i : ℕ)) +
      ∑ j : Fin q, Λ (Sum.inr j) * ((p : ℚ) + q - 1 - 2 * (j : ℕ))) : ℚ) : ℂ) • e := by sorry
