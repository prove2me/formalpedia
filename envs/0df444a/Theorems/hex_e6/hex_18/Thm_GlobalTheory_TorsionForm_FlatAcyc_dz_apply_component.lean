-- Prove2me | Theorems.hex_e6.hex_18.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_apply_component
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dz_apply_component
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:35:19.810132+00:00
-- url     : https://prove2.me/theorems/e6182116-4731-4a29-a595-00b40773f95e
-- title:
--   Flat Acyc: dz apply component
-- statement:
--   The Flat Acyc construction uses the dz apply component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L211-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L211-L216

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]

theorem GlobalTheory.TorsionForm.FlatAcyc.dz_apply_component {m : ℕ} {F : V → Ext m} {P : V} (hF : DifferentiableAt ℝ F P) (S : Finset (Fin m))
    (v : V) : d10 (fun Q => F Q S) P v = d10 F P v S := by sorry
