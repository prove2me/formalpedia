-- Prove2me | Theorems.hex_f9.hex_5a.Thm_GlobalTheory_WH_PullCoc_tD_comp
-- name    : GlobalTheory.WH.PullCoc.tD_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:48:55.717801+00:00
-- url     : https://prove2.me/theorems/f95a8ddc-8b3f-50f1-b9d8-5a5af146432b
-- title:
--   Pull Coc: t D comp
-- statement:
--   The Pull Coc construction uses the t D comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L27-L36

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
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
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory GlobalTheory.WH GlobalTheory.WH.PullCoc
variable {k : Type} [Field k] {ι : Type} [LinearOrder ι] {E E' : Type} [AddCommGroup E] [Module k E]
  [AddCommGroup E'] [Module k E']

theorem GlobalTheory.WH.PullCoc.tD_comp (φ : E →ₗ[k] E') (w : ι → Module.End k E) (w' : ι → Module.End k E')
    (κ : Module.End k E) (κ' : Module.End k E')
    (h : ∀ i, φ ∘ₗ w i = w' i ∘ₗ φ) (hκ : φ ∘ₗ κ = κ' ∘ₗ φ) (c : Finset ι → E) :
    (fun t => φ (tD w κ c t)) = tD w' κ' (fun t => φ (c t)) := by sorry
