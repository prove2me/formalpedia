-- Prove2me | Theorems.hex_ea.hex_51.Thm_GlobalTheory_CapKilled_finite_of_finiteness
-- name    : GlobalTheory.CapKilled.finite_of_finiteness
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T04:51:48.313767+00:00
-- url     : https://prove2.me/theorems/ea510128-8259-5aa7-a689-46aed0740c7d
-- title:
--   Cap Killed: finite of finiteness
-- statement:
--   The Cap Killed construction uses the finite of finiteness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSlowlyIncreasingKilledCapelliPo.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSlowlyIncreasingKilledCapelliPo.lean#L15-L42

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKilled
import Definitions.hex_30.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantApproxIdentityRealLieSmoothinStatement
import Definitions.hex_63.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameInvariantKilledSmoothSpaceCentreMemStatement
import Definitions.hex_6e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDetEqLinearCombinationNatNodesStatement
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKilledCapelliSpaceFiniteDimensionalOfFinitenStatement
import Definitions.hex_bb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliKilledSlowlyIncreasingSmoothingMemStatement
import Definitions.hex_aa.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSlowlyIncreasingKilledCapelliPo
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth Filter Topology

theorem GlobalTheory.CapKilled.finite_of_finiteness : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (b : ℕ),
    (∀ (L : Subgroup (GL (Fin b) (Af E))), IsOpen (L : Set (GL (Fin b) (Af E))) → ∀ W : Submodule ℂ (Kinf E b → ℂ),
      FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E b) → ℂ), X.Finite → ∀ N : ℕ,
        FiniteDimensional ℂ (Submodule.span ℂ (GlobalTheory.HCF.formsGL E b L W X N))) →
    ∀ (L : Subgroup (GL (Fin b) (Af E))), IsOpen (L : Set (GL (Fin b) (Af E))) → ∀ W : Submodule ℂ (Kinf E b → ℂ),
      FiniteDimensional ℂ W → ∀ q : (E →+* ℂ) → ℂ → Polynomial ℂ, (∀ τ u, q τ u ≠ 0) →
      ∃ V : Submodule ℂ (Sm E b), FiniteDimensional ℂ V ∧ ∀ ψ : Sm E b, (∀ γ g, ψ.1 (ratGL E b γ * g) = ψ.1 g) →
        (∀ k ∈ L, finRep E b k ψ = ψ) → (∀ g : GA E b, (fun k : Kinf E b => (cptRep E b k ψ).1 g) ∈ W) →
        (∀ g, ∃ (C : ℝ) (N : ℕ), ∀ y, ‖ψ.1 (g * infGL E b y)‖ ≤ C * height y ^ N) →
        (∀ τ u, Polynomial.aeval (cap τ u) (q τ u) ψ = 0) → ψ ∈ V := by sorry
