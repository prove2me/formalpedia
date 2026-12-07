-- Prove2me | Theorems.hex_de.hex_1a.Thm_CompanionTheory_WaveGrid_gap_mono
-- name    : CompanionTheory.WaveGrid.gap_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:56:02.294463+00:00
-- url     : https://prove2.me/theorems/de1a4d54-b4aa-5c22-8374-89a216e34e06
-- title:
--   Wave Grid: gap mono
-- statement:
--   The Wave Grid construction uses the gap mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/KDecayOfGap.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/KDecayOfGap.lean#L31-L32

import Definitions.hex_0c.hex_c6.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_AsmDiff
import Definitions.hex_1b.hex_d6.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GridsText
import Definitions.hex_bf.hex_08.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_LimBdSh
import Definitions.hex_69.hex_76.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefFacts
import Definitions.hex_bd.hex_86.Def_CompanionTheory_AutomorphicTheory_KFiniteVectors_KDecay
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_77.hex_b2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_KDecayOfGap
import Theorems.hex_bb.hex_66.Thm_CompanionTheory_LimBd_Main_eigStr_of_steps
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants
open CompanionTheory.LimBd.Main (GfPoly SpanPow CoefSmooth CoefCC CoefEig PhZero BetaInfZero ZuckT ZuckDualT Box KDecay
  eigStr_of_steps)
open CompanionTheory.WaveGrid.Coef

theorem CompanionTheory.WaveGrid.gap_mono {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {h h' : ℝ} (hg : PI.ZuckTensor.GapAtLeast ε lam h)
    (hh : h' ≤ h) : PI.ZuckTensor.GapAtLeast ε lam h' := by sorry
