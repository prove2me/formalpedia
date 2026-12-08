-- Prove2me | Theorems.hex_fe.hex_3e.Thm_CompanionTheory_WaveGrid_WEnd_num_of
-- name    : CompanionTheory.WaveGrid.WEnd.num_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:02:00.59998+00:00
-- url     : https://prove2.me/theorems/fe3e2205-074a-523b-9965-211957606557
-- title:
--   WEnd: num of
-- statement:
--   The WEnd construction uses the num of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/PowFourLeRpowNineHalves.lean#L40-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/PowFourLeRpowNineHalves.lean#L40-L56

import Definitions.hex_07.hex_7d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefOfOfWsp
import Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
import Theorems.hex_77.hex_95.Thm_CompanionTheory_LimBd_Main_gap_of_box
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WEnd
open MeasureTheory Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.QuantumDeterminants CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open CompanionTheory.WaveGrid.Coef CompanionTheory.WaveGrid.WAt
open CompanionTheory.WaveGrid.MomL (mnr momL)
open CompanionTheory.LimBd.Main (ZuckT ZuckDualT Wsp Box gap_of_box)
open scoped ENNReal

theorem CompanionTheory.WaveGrid.WEnd.num_of {k r : ℕ} (hk : 1 ≤ k) {lam : Fin (2 * r + k + 1) → ℝ} {u : ℕ → ℝ} {b bv ga h : ℝ} {q0 : ℕ}
    (hlam : IsHCParam lam) (hu : HypType k r lam u b)
    (hc : ∀ a : Fin (2 * r + k + 1), a.val + 1 < k → 0 ≤ lam a ∧ lam a ≤ bv / 8)
    (hn : ∀ a : Fin (2 * r + k + 1), k ≤ a.val + 1 → -2 * bv ≤ lam a ∧ lam a ≤ -bv) (hb : ∀ a, |lam a| ≤ b)
    (hg : ∀ a c, a < c → ga ≤ lam a - lam c) (hh : GapAtLeast (PI.BesselPeriodGGP.eps48 k r) lam h)
    (hok : ThreeDimData.GapOK k r (h / 4)) (h1 : 100 * ((q0 : ℝ) + 1) ≤ ga) (h2 : 100 * ((q0 : ℝ) + 1) ≤ h)
    (h3 : 10 ^ 6 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 7 ≤ bv) : BranchingSupport.Num k r lam u b bv ga h q0 := by sorry
