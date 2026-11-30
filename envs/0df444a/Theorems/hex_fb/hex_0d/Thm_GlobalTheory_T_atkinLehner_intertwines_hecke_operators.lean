-- Prove2me | Theorems.hex_fb.hex_0d.Thm_GlobalTheory_T_atkinLehner_intertwines_hecke_operators
-- name    : GlobalTheory.T.atkinLehner_intertwines_hecke_operators
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:48:39.544414+00:00
-- url     : https://prove2.me/theorems/fb0da32f-e8c2-5e3d-881b-489a2034b513
-- title:
--   T: atkin Lehner intertwines hecke operators
-- statement:
--   The T construction uses the atkin Lehner intertwines hecke operators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerIntertwinesHeckeOperatorsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerIntertwinesHeckeOperatorsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerIntertwinesHeckeOperators
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_5c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerIntertwinesHeckeOperatorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.atkinLehner_intertwines_hecke_operators : ∀ (k N l : ℕ) (χ : DirichletCharacter ℂ N) (a a' : ℕ → ℂ) (a₀ b₀ c₀ d₀ : ℤ), N * a₀ * d₀ - l * b₀ * c₀ = 1 → 1 ≤ k → 0 < N → l.Prime → ¬ l ∣ N → MF k (N * l) (ch χ) a → MF k (N * l) (ch χ⁻¹) a' → qs a' = slz k !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] (qs a) → (∀ q : ℕ, q.Prime → ¬ q ∣ N * l → slz k !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] (qs (To k (ch χ q) q a)) = (ch χ q : ℂ) • qs (To k (ch χ⁻¹ q) q a')) ∧ slz k !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] (qs (Uo l a)) = (ch χ l : ℂ) • qs (Uo l a') := by sorry
