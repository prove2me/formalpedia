-- Prove2me | Theorems.hex_ee.hex_8d.Thm_GlobalTheory_DatumOfMatrices_eq_sum_epsPairing_smul
-- name    : GlobalTheory.DatumOfMatrices.eq_sum_epsPairing_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:36:13.033003+00:00
-- url     : https://prove2.me/theorems/ee8d5ca7-de9b-5de5-a2a2-09084db3cdb4
-- title:
--   Datum Of Matrices: eq sum eps Pairing smul
-- statement:
--   The Datum Of Matrices construction uses the eq sum eps Pairing smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqSumEpsPairingSmul.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqSumEpsPairingSmul.lean#L60-L74

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExact
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_e3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSumEpsPairingSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.DatumOfMatrices
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O]

theorem GlobalTheory.DatumOfMatrices.eq_sum_epsPairing_smul {ε : PreTilt O p} (hε : IsPrimitiveSystem ε) (C : Type) [Field C]
    [Algebra O C] [IsIntegrallyClosedIn O C] [IsAlgClosed C] [CharZero C] (G : PDivGroup p O)
    (tb : Module.Basis (Fin G.height) ℤ_[p] G.Tate) (χ : Fin G.height → G.dual.Tate)
    (hpair : ∀ m m', epsPairing hε G (tb m) (χ m') = if m = m' then 1 else 0)
    (χ0 : G.dual.Tate) : χ0 = ∑ m', epsPairing hε G (tb m') χ0 • χ m' := by sorry
