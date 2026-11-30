-- Prove2me | Theorems.hex_ee.hex_08.Thm_GlobalTheory_CompanionTheory_SatakeBound_tendsto_coeff_mul_one_sub
-- name    : GlobalTheory.CompanionTheory.SatakeBound.tendsto_coeff_mul_one_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:15.947459+00:00
-- url     : https://prove2.me/theorems/ee0866bb-2bef-5f59-898e-f83353c4141f
-- title:
--   Satake Bound: tendsto coeff mul one sub
-- statement:
--   The Satake Bound construction uses the tendsto coeff mul one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffEqPowOfMulOneSub.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffEqPowOfMulOneSub.lean#L8-L18

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeffEqPowOfMulOneSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
open PowerSeries Filter Topology

theorem GlobalTheory.CompanionTheory.SatakeBound.tendsto_coeff_mul_one_sub (G : ℂ⟦X⟧) (b : ℂ)
    (h : Tendsto (fun j => coeff j G) atTop (𝓝 0)) :
    Tendsto (fun j => coeff j (G * (1 - C b * X))) atTop (𝓝 0) := by sorry
