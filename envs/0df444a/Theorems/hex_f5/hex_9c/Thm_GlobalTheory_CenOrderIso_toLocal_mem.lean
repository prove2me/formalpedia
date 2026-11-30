-- Prove2me | Theorems.hex_f5.hex_9c.Thm_GlobalTheory_CenOrderIso_toLocal_mem
-- name    : GlobalTheory.CenOrderIso.toLocal_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:29.426137+00:00
-- url     : https://prove2.me/theorems/f59ca618-5df9-5a30-a36d-42a85499adc6
-- title:
--   Cen Order Iso: to Local mem
-- statement:
--   The Cen Order Iso construction uses the to Local mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingOfIntegersTensorPadicEquivAdjoin.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingOfIntegersTensorPadicEquivAdjoin.lean#L44-L59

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

theorem GlobalTheory.CenOrderIso.toLocal_mem (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (x : 𝓞 F ⊗[ℤ] ℤ_[ℓ]) :
    toLocal F ℓ x ∈ cenOrder ℓ F := by sorry
