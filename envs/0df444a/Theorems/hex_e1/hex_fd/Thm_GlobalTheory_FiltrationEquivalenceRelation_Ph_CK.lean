-- Prove2me | Theorems.hex_e1.hex_fd.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ph_CK
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Ph_CK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:26.096235+00:00
-- url     : https://prove2.me/theorems/e1fdbcab-50ea-5fa9-98ca-5840d6e0ef18
-- title:
--   Filtration Equivalence Relation: Ph CK
-- statement:
--   The Filtration Equivalence Relation construction uses the Ph CK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L713-L722
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L713-L722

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
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}

theorem GlobalTheory.FiltrationEquivalenceRelation.Ph_CK (h : Rep E) (hU : KSt E U) (hπ : IsPr π U) (k : ℕ) (x y : V) :
    ⟪Ph E π k x, Ph E π k (CK E y)⟫_ℂ = ∑ a, ∑ b, ⟪Ph E π k (Kc E a b x), Ph E π k (Kc E a b y)⟫_ℂ := by sorry
