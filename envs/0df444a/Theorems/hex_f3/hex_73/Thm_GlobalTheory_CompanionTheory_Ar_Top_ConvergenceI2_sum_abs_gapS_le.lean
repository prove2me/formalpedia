-- Prove2me | Theorems.hex_f3.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Top_ConvergenceI2_sum_abs_gapS_le
-- name    : GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2.sum_abs_gapS_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:02.815253+00:00
-- url     : https://prove2.me/theorems/f37349b8-35d6-5643-908e-447b5899b5c7
-- title:
--   Convergence I2: sum abs gap S le
-- statement:
--   The Convergence I2 construction uses the sum abs gap S le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerConvI2.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerConvI2.lean#L47-L64

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreementStatement
import Definitions.hex_57.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerConvI2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2.sum_abs_gapS_le (lam : Wt Ψ N) (u : ℝ) :
    ∑ o, |PB.gapS (fun x : Ψ × Fin N => lam x.1 x.2) u o| ≤ 2 * l1 lam + |u| := by sorry
