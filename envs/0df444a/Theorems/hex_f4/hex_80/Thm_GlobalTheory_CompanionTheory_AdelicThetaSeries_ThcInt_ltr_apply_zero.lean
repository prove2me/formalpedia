-- Prove2me | Theorems.hex_f4.hex_80.Thm_GlobalTheory_CompanionTheory_AdelicThetaSeries_ThcInt_ltr_apply_zero
-- name    : GlobalTheory.CompanionTheory.AdelicThetaSeries.ThcInt.ltr_apply_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:48:36.995673+00:00
-- url     : https://prove2.me/theorems/f4807a61-bbc7-5faa-be11-e992ca279cde
-- title:
--   Thc Int: ltr apply zero
-- statement:
--   The Thc Int construction uses the ltr apply zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaCIntLtrSubThetaCConst.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaCIntLtrSubThetaCConst.lean#L37-L38

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_78.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntLtrSubThetaCConst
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
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicThetaSeries
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
open GlobalTheory.CompanionTheory.AdelicThetaSeries.ThcInt

theorem GlobalTheory.CompanionTheory.AdelicThetaSeries.ThcInt.ltr_apply_zero (A : GL ι 𝔸[k]) (F : (ι → 𝔸[k]) → ℂ) : ltr A F 0 = F 0 := by sorry
