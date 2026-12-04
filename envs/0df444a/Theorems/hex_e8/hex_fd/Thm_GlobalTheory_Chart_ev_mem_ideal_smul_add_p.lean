-- Prove2me | Theorems.hex_e8.hex_fd.Thm_GlobalTheory_Chart_ev_mem_ideal_smul_add_p
-- name    : GlobalTheory.Chart.ev_mem_ideal_smul_add_p
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:11:30.682108+00:00
-- url     : https://prove2.me/theorems/e8fd9b27-f017-510c-b746-58e68458e6c4
-- title:
--   Chart: ev mem ideal smul add p
-- statement:
--   The Chart construction uses the ev mem ideal smul add p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvMemIdealSmulAddP.lean#L7-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvMemIdealSmulAddP.lean#L7-L50

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvMemIdealSmulAddP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory

theorem GlobalTheory.Chart.ev_mem_ideal_smul_add_p (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ)
    (c : QLog.Chart G d) (n : ℕ) (I : Ideal O) (h : MvPowerSeries (Fin d) O) :
    (∀ α, coeff α h ∈ I) → ∃ a ∈ I • (⊤ : Submodule O (G.A n)), ∃ b : G.A n,
      c.ev n h = a + (p : G.A n) * b := by sorry
