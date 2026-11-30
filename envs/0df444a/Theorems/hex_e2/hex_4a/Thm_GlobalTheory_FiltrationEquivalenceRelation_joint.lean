-- Prove2me | Theorems.hex_e2.hex_4a.Thm_GlobalTheory_FiltrationEquivalenceRelation_joint
-- name    : GlobalTheory.FiltrationEquivalenceRelation.joint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:18:52.08589+00:00
-- url     : https://prove2.me/theorems/e24a4b48-d266-57be-bb82-881b04d539bf
-- title:
--   Filtration Equivalence Relation: joint
-- statement:
--   The Filtration Equivalence Relation construction uses the joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L43-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L43-L69

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.FiltrationEquivalenceRelation.joint {ι : Type} (f : ι → Module.End ℂ V) (hc : ∀ i j x, f i (f j x) = f j (f i x)) :
    ∀ (n : ℕ) (S : Submodule ℂ V), FiniteDimensional ℂ S → Module.finrank ℂ S = n → S ≠ ⊥ →
      (∀ i, ∀ x ∈ S, f i x ∈ S) → ∃ v ∈ S, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, f i v = c • v := by sorry
