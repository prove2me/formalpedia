-- Prove2me | Theorems.hex_e0.hex_48.Thm_GlobalTheory_CobSwap_swap_sub
-- name    : GlobalTheory.CobSwap.swap_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:37:27.509335+00:00
-- url     : https://prove2.me/theorems/e0482547-b385-55d0-b45f-e192f98ea5ee
-- title:
--   Cob Swap: swap sub
-- statement:
--   The Cob Swap construction uses the swap sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapVariableGroupsFormalGroupLawCoboundaryOneCom.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapVariableGroupsFormalGroupLawCoboundaryOneCom.lean#L45-L48

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_19.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapVariableGroupsFormalGroupLawCoboundaryOneCom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.CobSwap

theorem GlobalTheory.CobSwap.swap_sub {R : Type} [CommRing R] {d : ℕ} (a b : MvPowerSeries (Fin d ⊕ Fin d) R) :
    swap (a - b) = swap a - swap b := by sorry
