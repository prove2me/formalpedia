-- Prove2me | Theorems.hex_f2.hex_10.Thm_GlobalTheory_T_besselStep_diagonalCoordinates_mem_complementIdeal
-- name    : GlobalTheory.T.besselStep_diagonalCoordinates_mem_complementIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:04:47.918746+00:00
-- url     : https://prove2.me/theorems/f210eead-fa58-5fc7-a940-f11c95a5a071
-- title:
--   T: bessel Step diagonal Coordinates mem complement Ideal
-- statement:
--   The T construction uses the bessel Step diagonal Coordinates mem complement Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselStepDiagonalCoordinatesMemComplementIdealStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselStepDiagonalCoordinatesMemComplementIdealStatement.lean#L14-L15

import Mathlib
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepDiagonalCoordinatesMemComplementIdeal
import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_a4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepDiagonalCoordinatesMemComplementIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.XCharBF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.besselStep_diagonalCoordinates_mem_complementIdeal : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {F : Frames G}, Std F → ∀ (ρ : ℕ) (h : 2 * ρ + 2 ≤ D.R.m) (u : WO (negSp (G.V (.grid (2 * ρ + 2) 0))) (G.V (.grid (2 * ρ + 1) 0))), u ∈ latO _ _ (G.Λ (.grid (2 * ρ + 2) 0) : Set _) (G.Λ (.grid (2 * ρ + 1) 0) : Set _) (fun _ => True) → ∀ p : Fin ρ, ((F.dJ ρ h).pY ⬝ u ⬝ (F.dB ρ h).jY) p p ∈ complId (D.host.AA * G.pl.stAbar sc) := by sorry
