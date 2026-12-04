-- Prove2me | Theorems.hex_f9.hex_2c.Thm_GlobalTheory_CompanionTheory_RgHeA_TMapPf_isU_inner
-- name    : GlobalTheory.CompanionTheory.RgHeA.TMapPf.isU_inner
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:14:17.341808+00:00
-- url     : https://prove2.me/theorems/f92c13fb-59c8-57fd-a490-87f34c60674d
-- title:
--   TMap Pf: is U inner
-- statement:
--   The TMap Pf construction uses the is U inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMatrixCoefficientIntertwiner.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMatrixCoefficientIntertwiner.lean#L17-L18

import Mathlib
import Definitions.hex_7d.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
import Definitions.hex_6d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntegrableSquareStatement
import Definitions.hex_a3.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMatrixCoefficientIntertwiner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods PositivityTheory.RgHe.A
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA GlobalTheory.CompanionTheory.RgHeA.TMapPf
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  {ρ : Γ → (A →L[ℂ] A)}

theorem GlobalTheory.CompanionTheory.RgHeA.TMapPf.isU_inner (hU : IsU ρ) (g : Γ) (x y : A) : ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
