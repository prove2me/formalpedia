-- Prove2me | Theorems.hex_f4.hex_a2.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_sq_prod_rpow
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.sq_prod_rpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:51:00.762028+00:00
-- url     : https://prove2.me/theorems/f4a27691-e362-510c-b5e0-fe1d03bb1bec
-- title:
--   Bound: sq prod rpow
-- statement:
--   The Bound construction uses the sq prod rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanOrbitalIntegralHuaBound.lean#L252-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanOrbitalIntegralHuaBound.lean#L252-L259

import Mathlib
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
import Definitions.hex_23.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupCoordApply
import Definitions.hex_7c.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSeminormDiffSLe
import Definitions.hex_e1.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetConjUnitary
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanOrbitalIntegralHuaBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Arch GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.sq_prod_rpow {W : Type} [Fintype W] (M : ℕ) (D : W → ℝ) (hD : ∀ w, 0 < D w) :
    (∏ w, D w ^ (-(M : ℝ) / 2)) ^ 2 = ∏ w, ((D w)⁻¹) ^ M := by sorry
