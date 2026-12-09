-- Prove2me | Theorems.hex_e9.hex_da.Thm_GlobalTheory_CapKilled_finiteDimensional_space
-- name    : GlobalTheory.CapKilled.finiteDimensional_space
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:20:06.877623+00:00
-- url     : https://prove2.me/theorems/e9dad34f-7e55-5e30-8165-e7f7e7af10e2
-- title:
--   Cap Killed: finite Dimensional space
-- statement:
--   The Cap Killed construction uses the finite Dimensional space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameKilledCapelliSpaceFiniteDimensionalOfFiniten.lean#L27-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameKilledCapelliSpaceFiniteDimensionalOfFiniten.lean#L27-L120

import Mathlib
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKilled
import Definitions.hex_46.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfCommutingFiniteAlgebraJointEi
import Definitions.hex_e7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenforms
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainMeasureFinite
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
import Definitions.hex_c9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKilledCapelliSpaceFiniteDimensionalOfFiniten
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.AutGrowth
noncomputable section
open GlobalTheory GlobalTheory.CapKilled
open Polynomial

theorem GlobalTheory.CapKilled.finiteDimensional_space : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (b : ℕ), (∀ (L : Subgroup (GL (Fin b) (Af E))), IsOpen (L : Set (GL (Fin b) (Af E))) → ∀ W : Submodule ℂ (Kinf E b → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E b) → ℂ), X.Finite → ∀ N : ℕ, FiniteDimensional ℂ (Submodule.span ℂ (GlobalTheory.HCF.formsGL E b L W X N))) → (∀ (τ : E →+* ℂ) (u : ℂ), ∃ w : Fin (b + 1) → ℂ, cap (a := b) τ u = ∑ j : Fin (b + 1), w j • cap (a := b) τ ((j : ℕ) : ℂ)) → ∀ (L : Subgroup (GL (Fin b) (Af E))), IsOpen (L : Set (GL (Fin b) (Af E))) → ∀ W : Submodule ℂ (Kinf E b → ℂ), FiniteDimensional ℂ W → ∀ q : (E →+* ℂ) → ℂ → Polynomial ℂ, (∀ τ u, q τ u ≠ 0) → (∀ z ∈ Zalg E b, ∀ ψ ∈ GlobalTheory.CapKilled.space E b L W q, z ψ ∈ GlobalTheory.CapKilled.space E b L W q) → FiniteDimensional ℂ (GlobalTheory.CapKilled.space E b L W q) := by sorry
