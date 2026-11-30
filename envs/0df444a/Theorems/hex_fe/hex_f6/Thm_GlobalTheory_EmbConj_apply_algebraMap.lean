-- Prove2me | Theorems.hex_fe.hex_f6.Thm_GlobalTheory_EmbConj_apply_algebraMap
-- name    : GlobalTheory.EmbConj.apply_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:34:35.212871+00:00
-- url     : https://prove2.me/theorems/fef6609b-ba6e-4712-b8ca-baddad74b6eb
-- title:
--   Emb Conj: apply algebra Map
-- statement:
--   The Emb Conj construction uses the apply algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsomComp.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsomComp.lean#L26-L31

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.EmbConj
open GlobalTheory.PadicComplexHost
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EmbConj.apply_algebraMap {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] (t : Λ →+* 𝓞_ℂ_[p])
    (a : ℤ_[p]) : ((t (algebraMap ℤ_[p] Λ a) : 𝓞_ℂ_[p]) : ℂ_[p]) =
      algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℤ_[p] (PadicAlgCl p) a) := by sorry
