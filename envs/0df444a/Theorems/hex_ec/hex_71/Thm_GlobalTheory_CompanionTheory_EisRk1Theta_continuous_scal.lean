-- Prove2me | Theorems.hex_ec.hex_71.Thm_GlobalTheory_CompanionTheory_EisRk1Theta_continuous_scal
-- name    : GlobalTheory.CompanionTheory.EisRk1Theta.continuous_scal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:53:29.685143+00:00
-- url     : https://prove2.me/theorems/ec71437e-b43c-5c76-926b-5e370d54e72f
-- title:
--   Eis Rk1 Theta: continuous scal
-- statement:
--   The Eis Rk1 Theta construction uses the continuous scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSetIntegralOfContinuousUncurry.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSetIntegralOfContinuousUncurry.lean#L12-L24

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_83.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorantStatement
import Definitions.hex_fe.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralOfContinuousUncurry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Theta
variable {K : Type*} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.EisRk1Theta.continuous_scal : Continuous (scal : IdeleGroup K → GL (Fin 2) 𝔸[K]) := by sorry
