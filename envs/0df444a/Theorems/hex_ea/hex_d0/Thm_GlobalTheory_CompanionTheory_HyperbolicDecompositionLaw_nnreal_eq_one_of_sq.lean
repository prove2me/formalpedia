-- Prove2me | Theorems.hex_ea.hex_d0.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_nnreal_eq_one_of_sq
-- name    : GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.nnreal_eq_one_of_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:01:11.193049+00:00
-- url     : https://prove2.me/theorems/ead08b60-1e73-5271-aeb8-aa4dff2b8705
-- title:
--   Hyperbolic Decomposition Law: nnreal eq one of sq
-- statement:
--   The Hyperbolic Decomposition Law construction uses the nnreal eq one of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabilizerImageNoDualComponent.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabilizerImageNoDualComponent.lean#L20-L22

import Mathlib
import Definitions.hex_4f.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SphericalSplitting_SphericalEisensteinGrowth
import Definitions.hex_a2.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerImageNoDualComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW PositivityTheory.RegularEisensteinLemmas
open GlobalTheory.Core.Rk.SWLaw (zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
variable {D : D7} {T T₀ T' : HSp D} {r : ℕ}

theorem GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.nnreal_eq_one_of_sq {x : ℝ≥0} (h : x * x = 1) : x = 1 := by sorry
