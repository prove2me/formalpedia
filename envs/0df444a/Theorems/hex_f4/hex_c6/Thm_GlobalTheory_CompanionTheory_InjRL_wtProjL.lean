-- Prove2me | Theorems.hex_f4.hex_c6.Thm_GlobalTheory_CompanionTheory_InjRL_wtProjL
-- name    : GlobalTheory.CompanionTheory.InjRL.wtProjL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:12:10.503749+00:00
-- url     : https://prove2.me/theorems/f4c62d1c-42e2-574d-bcb6-d4e7e6184082
-- title:
--   Inj RL: wt Proj L
-- statement:
--   The Inj RL construction uses the wt Proj L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L388-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L388-L425

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InjRL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD

theorem GlobalTheory.CompanionTheory.InjRL.wtProjL {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {E1 E2 : Fin n → Fin n → Module.End ℂ V} (hP : IsPairA E1 E2)
    (hU : ∀ c (x y : V), inner ℂ (kA E1 E2 c c x) y = inner ℂ x (kA E1 E2 c c y))
    (hL : ∀ x : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ c, ∀ w ∈ S, kA E1 E2 c c w ∈ S)
    (D : Module.End ℂ (Cq n V)) (hD : ∀ c, Commute (FtL E1 E2 c) D) (τ : Fin n → ℝ) (t : Cq n V)
    (ht : WtL E1 E2 τ (D t)) : ∃ t' : Cq n V, WtL E1 E2 τ t' ∧ D t' = D t ∧ ∀ A, t A = 0 → t' A = 0 := by sorry
