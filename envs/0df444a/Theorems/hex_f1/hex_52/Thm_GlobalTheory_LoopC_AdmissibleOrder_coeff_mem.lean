-- Prove2me | Theorems.hex_f1.hex_52.Thm_GlobalTheory_LoopC_AdmissibleOrder_coeff_mem
-- name    : GlobalTheory.LoopC.AdmissibleOrder.coeff_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:34:52.7409+00:00
-- url     : https://prove2.me/theorems/f15235a7-a16f-51f9-bb1d-fe4bb7358805
-- title:
--   Admissible Order: coeff mem
-- statement:
--   The Admissible Order construction uses the coeff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPowLeCardFlagQuotient.lean#L94-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPowLeCardFlagQuotient.lean#L94-L135

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Definitions.hex_5e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPowLeCardFlagQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.AdmissibleOrder
open GlobalTheory.LoopC.Partner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V}

theorem GlobalTheory.LoopC.AdmissibleOrder.coeff_mem {g : ℕ} (F : LFlag S r T) (hL : IsLift Λ F) (hC : IsFixedConv Λ g F)
    (hind : ∀ b : Fin (r + 1) → E, ∑ j, b j • frame F j = 0 → b = 0) (c : Fin (r + 1) → 𝓞 E) {q : S.V}
    (hq : q ∈ XLam Λ F ⊔ Submodule.span (𝓞 E) {F.zt}) (h : ∑ j, c j • frame F j = (g : 𝓞 E) • q) (b : Fin (r + 1)) :
    c b ∈ Ideal.span {(g : 𝓞 E)} := by sorry
