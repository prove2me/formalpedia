-- Prove2me | Theorems.hex_ea.hex_b9.Thm_GlobalTheory_CompanionTheory_InjRL_suppL_sub
-- name    : GlobalTheory.CompanionTheory.InjRL.suppL_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:34:20.564879+00:00
-- url     : https://prove2.me/theorems/eab9fda0-9516-47ff-ae4f-0fad6d1f3638
-- title:
--   Inj RL: supp L sub
-- statement:
--   The Inj RL construction uses the supp L sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L443-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L443-L448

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

theorem GlobalTheory.CompanionTheory.InjRL.suppL_sub {n : ℕ} {V : Type} [AddCommGroup V] {P : Lt n → Prop} {x y : Cq n V} (hx : SuppL P x)
    (hy : SuppL P y) : SuppL P (x - y) := by sorry
