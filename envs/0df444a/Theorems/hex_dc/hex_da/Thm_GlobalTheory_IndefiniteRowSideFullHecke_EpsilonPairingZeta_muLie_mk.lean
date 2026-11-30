-- Prove2me | Theorems.hex_dc.hex_da.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_muLie_mk
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.muLie_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:06:07.521594+00:00
-- url     : https://prove2.me/theorems/dcdae8fd-299a-58d9-b44d-c81dcccf2e9c
-- title:
--   Epsilon Pairing Zeta: mu Lie mk
-- statement:
--   The Epsilon Pairing Zeta construction uses the mu Lie mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/EpsilonPairingZeta.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/EpsilonPairingZeta.lean#L137-L139

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable [IsDomain O] {ε : PreTilt O p} (hε : IsPrimitiveSystem ε)
omit [IsDomain O]

theorem GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.muLie_mk (m : Fin 1 → O) : muLie ε ((mult ε).Fil.mkQ m) (dlogT p O) = m 0 := by sorry
