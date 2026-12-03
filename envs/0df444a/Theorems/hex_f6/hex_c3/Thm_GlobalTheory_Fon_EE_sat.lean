-- Prove2me | Theorems.hex_f6.hex_c3.Thm_GlobalTheory_Fon_EE_sat
-- name    : GlobalTheory.Fon.EE_sat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:21:55.238016+00:00
-- url     : https://prove2.me/theorems/f6c37254-09c3-5f33-9c81-0164993aef90
-- title:
--   Fon: EE sat
-- statement:
--   The Fon construction uses the EE sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean#L478-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean#L478-L481

import Mathlib
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
open GlobalTheory GlobalTheory.Fon
variable (l : ℕ) (O : Type) [CommRing O] (n : ℕ)

theorem GlobalTheory.Fon.EE_sat (a : LetA O n) (k : ℕ)
    (h : algebraMap (LetA O n) (EE l O n) a ∈ Ideal.span {(l : EE l O n) ^ k}) :
    ∃ b : LetA O n, a = (l : LetA O n) ^ k * b := by sorry
