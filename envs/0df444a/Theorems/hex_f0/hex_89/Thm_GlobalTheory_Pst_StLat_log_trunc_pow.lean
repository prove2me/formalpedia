-- Prove2me | Theorems.hex_f0.hex_89.Thm_GlobalTheory_Pst_StLat_log_trunc_pow
-- name    : GlobalTheory.Pst.StLat.log_trunc_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:33:41.496866+00:00
-- url     : https://prove2.me/theorems/f0894bde-5ac1-5894-9a2b-2da22d222b9c
-- title:
--   St Lat: log trunc pow
-- statement:
--   The St Lat construction uses the log trunc pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogPeriodCongruenceBdr.lean#L31-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogPeriodCongruenceBdr.lean#L31-L143

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_71.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsBis
import Definitions.hex_b6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogPeriodCongruenceBdr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.StLat

theorem GlobalTheory.Pst.StLat.log_trunc_pow : ∀ (l : ℕ) [Fact l.Prime] (ϖ : Per.Fl l), Per.kerP l = Ideal.span {beta ϖ} →
  (∀ n : ℕ, Per.FilP l n = Ideal.span {betaD ϖ ^ n}) → ∀ u : Per.BdRp l, IsLogP (beta ϖ) u →
  ∀ m : ℕ, 1 ≤ m → ∃ s ∈ Sg ϖ, ∃ e : Per.BdRp l, (e = 1 ∨ e = -1) ∧
    betaD ϖ ^ (2 * l ^ m) ∣ ((l : ℕ) : Per.BdRp l) * (((l : ℕ) : Per.BdRp l) ^ (m - 1) * u - s) -
      e * betaD ϖ ^ (l ^ m) := by sorry
