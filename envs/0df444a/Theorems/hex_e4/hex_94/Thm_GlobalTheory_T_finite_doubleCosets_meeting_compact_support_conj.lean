-- Prove2me | Theorems.hex_e4.hex_94.Thm_GlobalTheory_T_finite_doubleCosets_meeting_compact_support_conj
-- name    : GlobalTheory.T.finite_doubleCosets_meeting_compact_support_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:05:21.192559+00:00
-- url     : https://prove2.me/theorems/e4941a6f-c8e4-569c-93c3-cfdb4cd1ed26
-- title:
--   T: finite double Cosets meeting compact support conj
-- statement:
--   The T construction uses the finite double Cosets meeting compact support conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDoubleCosetsMeetingCompactSupportConjStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDoubleCosetsMeetingCompactSupportConjStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fb.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetsMeetingCompactSupportConj
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_d4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetsMeetingCompactSupportConjStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_doubleCosets_meeting_compact_support_conj : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (T K : Subgroup G) (y : G) (f : G → ℂ), IsCompact (K : Set G) → HasCompactSupport f → (∀ C : Set G, IsCompact C → {q : DoubleCoset.Quotient (T : Set G) (K : Set G) | (Quotient.out q)⁻¹ * y * Quotient.out q ∈ C}.Finite) → {q : DoubleCoset.Quotient (T : Set G) (K : Set G) | ∃ k ∈ K, f ((Quotient.out q * k)⁻¹ * y * (Quotient.out q * k)) ≠ 0}.Finite := by sorry
