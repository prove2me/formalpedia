-- Prove2me | Theorems.hex_f4.hex_53.Thm_GlobalTheory_LocalUnit_exists_primitive
-- name    : GlobalTheory.LocalUnit.exists_primitive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:34.460477+00:00
-- url     : https://prove2.me/theorems/f453d947-a5f0-55b2-a7a1-02467398f154
-- title:
--   Local Unit: exists primitive
-- statement:
--   The Local Unit construction uses the exists primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L52-L64

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LePreimageOfClosedPoint
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
import Definitions.hex_94.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsHolds
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.LocalUnit
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {σ : Type} [Finite σ]
omit [Finite σ]

theorem GlobalTheory.LocalUnit.exists_primitive [IsLocalRing O] (hv : v.Integers O) {H : MvPowerSeries σ O} {m₀ : σ →₀ ℕ}
    (h : ∀ m, v (algebraMap O C (coeff m H)) ≤ v (algebraMap O C (coeff m₀ H))) (h0 : coeff m₀ H ≠ 0) :
    ∃ H' : MvPowerSeries σ O, H = MvPowerSeries.C (coeff m₀ H) * H' ∧
      MvPowerSeries.map (IsLocalRing.residue O) H' ≠ 0 := by sorry
