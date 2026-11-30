-- Prove2me | Theorems.hex_ee.hex_75.Thm_P2M_GlobalTheory_T_exists_finiteDimensional_forall_map_mem__62c8cf50ff25
-- name    : P2M_GlobalTheory_T_exists_finiteDimensional_forall_map_mem__62c8cf50ff25
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:26:56.906271+00:00
-- url     : https://prove2.me/theorems/ee75894e-a5fa-535b-badd-6d51633acc7c
-- title:
--   P2 M Global Theory T exists finite Dimensional forall map mem  62c8cf50ff25: P2 M Global Theory T exists finite Dimensional forall map mem  62c8cf50ff25
-- statement:
--   The P2 M Global Theory T exists finite Dimensional forall map mem  62c8cf50ff25 construction uses the P2 M Global Theory T exists finite Dimensional forall map mem  62c8cf50ff25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteDimensionalForallMapMemStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteDimensionalForallMapMemStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMem
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_finiteDimensional_forall_map_mem__62c8cf50ff25 : ∀ (p q : ℕ) (M : GKMod p q), AdmGK M → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V), IsKLieAct act → ∀ W : Submodule ℂ V, FiniteDimensional ℂ W → KStable act W → (∀ v ∈ W, v ∈ ⨆ μ : Ix p q → ℚ, wtSub act μ) → ∃ E : Submodule ℂ M.V, FiniteDimensional ℂ E ∧ ∀ φ : V →ₗ[ℂ] M.V, (∀ Z, IsKC Z → ∀ v, φ (act Z v) = M.act Z (φ v)) → ∀ v ∈ W, φ v ∈ E := by sorry

alias «GlobalTheory».«T».«exists_finiteDimensional_forall_map_mem'» := P2M_GlobalTheory_T_exists_finiteDimensional_forall_map_mem__62c8cf50ff25
