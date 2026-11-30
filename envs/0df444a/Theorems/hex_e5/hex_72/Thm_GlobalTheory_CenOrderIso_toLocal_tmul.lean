-- Prove2me | Theorems.hex_e5.hex_72.Thm_GlobalTheory_CenOrderIso_toLocal_tmul
-- name    : GlobalTheory.CenOrderIso.toLocal_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:27.909334+00:00
-- url     : https://prove2.me/theorems/e5727efd-1822-5051-953b-9d48b7a555ee
-- title:
--   Cen Order Iso: to Local tmul
-- statement:
--   The Cen Order Iso construction uses the to Local tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingOfIntegersTensorPadicEquivAdjoin.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingOfIntegersTensorPadicEquivAdjoin.lean#L16-L17

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_66.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingOfIntegersTensorPadicEquivAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKInvGood
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CenOrderIso

theorem GlobalTheory.CenOrderIso.toLocal_tmul (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (c : 𝓞 F) (a : ℤ_[ℓ]) :
    toLocal F ℓ (c ⊗ₜ[ℤ] a) = (a : ℚ_[ℓ]) ⊗ₜ[ℚ] (c : F) := by sorry
