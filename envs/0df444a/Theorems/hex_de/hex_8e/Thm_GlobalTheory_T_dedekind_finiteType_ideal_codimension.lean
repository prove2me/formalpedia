-- Prove2me | Theorems.hex_de.hex_8e.Thm_GlobalTheory_T_dedekind_finiteType_ideal_codimension
-- name    : GlobalTheory.T.dedekind_finiteType_ideal_codimension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:50:55.192117+00:00
-- url     : https://prove2.me/theorems/de8e961a-c5d9-44f4-937c-c4339c944212
-- title:
--   T: dedekind finite Type ideal codimension
-- statement:
--   The T construction uses the dedekind finite Type ideal codimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DedekindFiniteTypeIdealCodimensionStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DedekindFiniteTypeIdealCodimensionStatement.lean#L5-L8

import Mathlib
import Definitions.hex_83.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DedekindFiniteTypeIdealCodimension
import Definitions.hex_d0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DedekindFiniteTypeIdealCodimensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dedekind_finiteType_ideal_codimension : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A], (∀ I : Ideal A, I ≠ ⊥ → Module.Finite k (A ⧸ I)) ∧ (∀ P : Ideal A, P.IsMaximal → Module.finrank k (A ⧸ P) = 1 ∧ ∃ φ : A →ₐ[k] k, ∀ u, u ∈ P ↔ φ u = 0) ∧
 (∀ I J : Ideal A, I ≠ ⊥ → J ≠ ⊥ → Module.finrank k (A ⧸ (I * J)) = Module.finrank k (A ⧸ I) + Module.finrank k (A ⧸ J)) ∧
 (∀ I J : Ideal A, I ≠ ⊥ → I ≤ J → Module.finrank k (A ⧸ I) ≤ Module.finrank k (A ⧸ J) → I = J) := by sorry
