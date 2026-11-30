-- Prove2me | Theorems.hex_e0.hex_23.Thm_GlobalTheory_CompanionTheory_InjRL_bdL_apply
-- name    : GlobalTheory.CompanionTheory.InjRL.bdL_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:12:09.779185+00:00
-- url     : https://prove2.me/theorems/e02341a0-d56e-587c-8ba9-2153095fcc05
-- title:
--   Inj RL: bd L apply
-- statement:
--   The Inj RL construction uses the bd L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L38-L46

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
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
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
open Classical

theorem GlobalTheory.CompanionTheory.InjRL.bdL_apply (S : Lt n → Prop) (E1 E2 : Fin n → Fin n → Module.End ℂ V) (x : Cq n V) (A : Finset (Lt n)) :
    bdL S E1 E2 x A = (∑ l : Lt n, if S l then xL E1 E2 l (annL l x A) else 0) +
      ∑ l : Lt n, ∑ m : Lt n, ∑ k : Lt n, if TriL S l m k then creL k (annL m (annL l x)) A else 0 := by sorry
