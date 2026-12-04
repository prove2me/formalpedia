-- Prove2me | Theorems.hex_f7.hex_c6.Thm_P2M_GlobalTheory_PairingEv_chart_ev__monomial_6a4c038551a4
-- name    : P2M_GlobalTheory_PairingEv_chart_ev__monomial_6a4c038551a4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:24.893314+00:00
-- url     : https://prove2.me/theorems/f7c6ab96-4baf-577b-a01e-66969c7692ce
-- title:
--   P2 M Global Theory Pairing Ev chart ev  monomial 6a4c038551a4: P2 M Global Theory Pairing Ev chart ev  monomial 6a4c038551a4
-- statement:
--   The P2 M Global Theory Pairing Ev chart ev  monomial 6a4c038551a4 construction uses the P2 M Global Theory Pairing Ev chart ev  monomial 6a4c038551a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPairingChartPartialDerivativeModMax.lean#L57-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPairingChartPartialDerivativeModMax.lean#L57-L71

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLt
import Definitions.hex_e4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstRestrictSumVariables
import Definitions.hex_9d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPairingChartPartialDerivativeModMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open TensorProduct
open GlobalTheory GlobalTheory.PairingEv

theorem P2M_GlobalTheory_PairingEv_chart_ev__monomial_6a4c038551a4 {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {d : ℕ}
    (c : QLog.Chart G d) (n : ℕ) (α β : Fin d →₀ ℕ) :
    c.ev₂ n (monomial (α.sumElim β) 1) = c.ev n (monomial α 1) ⊗ₜ[O] c.ev n (monomial β 1) := by sorry

alias «GlobalTheory».«PairingEv».«chart_ev₂_monomial» := P2M_GlobalTheory_PairingEv_chart_ev__monomial_6a4c038551a4
