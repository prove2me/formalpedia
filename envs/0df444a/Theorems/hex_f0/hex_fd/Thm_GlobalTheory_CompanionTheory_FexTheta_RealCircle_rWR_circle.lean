-- Prove2me | Theorems.hex_f0.hex_fd.Thm_GlobalTheory_CompanionTheory_FexTheta_RealCircle_rWR_circle
-- name    : GlobalTheory.CompanionTheory.FexTheta.RealCircle.rWR_circle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:30.426144+00:00
-- url     : https://prove2.me/theorems/f0fddd24-e30b-5070-ab4b-9bd7f2a84ea5
-- title:
--   Real Circle: r WR circle
-- statement:
--   The Real Circle construction uses the r WR circle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionUnitRotation.lean#L35-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionUnitRotation.lean#L35-L62

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
import Definitions.hex_67.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionUnitRotation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.RealCircle

theorem GlobalTheory.CompanionTheory.FexTheta.RealCircle.rWR_circle (a b c d : ℝ) {Φ : ℂ → ℂ} {u k : ℂ} (hu : ‖u‖ = 1)
    (hΦ : ∀ z, Φ (z * u) = k * Φ z) (x : ℂ) :
    rWR a b c d Φ (x * u) = k * rWR a b c d Φ x := by sorry
