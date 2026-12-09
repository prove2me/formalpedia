-- Prove2me | Theorems.hex_e5.hex_b9.Thm_GlobalTheory_CompanionTheory_CartFrames_exists_frames
-- name    : GlobalTheory.CompanionTheory.CartFrames.exists_frames
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:04:14.083009+00:00
-- url     : https://prove2.me/theorems/e5b9e4f9-0798-538f-93d7-3bc276723984
-- title:
--   Cart Frames: exists frames
-- statement:
--   The Cart Frames construction uses the exists frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PosDefFactor.lean#L135-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PosDefFactor.lean#L135-L143

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_28.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PosDefFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CartFrames
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.CartFrames.exists_frames : ∀ (D : D7) (V : HSp D) (θ : InfFam D) (s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ), IsInfFam θ → (∀ τ, IsCartanInv (gramAt D V τ) (s τ)) → ∃ (ε : D.what₂.Tau → Fin V.rank → Bool) (fr : D.what₂.Tau → GL (Fin V.rank) ℂ), PositivityTheory.SiegelWeilFormula.Gen.IsFrames (HSpace.gram V) θ ε fr ∧ ∀ τ, ((fr τ).1)ᴴ * (gramAt D V τ * s τ) * (fr τ).1 = 1 := by sorry
