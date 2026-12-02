-- Prove2me | Theorems.hex_ff.hex_59.Thm_Formalism_L2_Rows_IsoWith_scale_normSq
-- name    : Formalism.L2.Rows.IsoWith.scale_normSq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:07:24.507358+00:00
-- url     : https://prove2.me/theorems/ff592163-7636-5787-8077-2e8aa2cf94d4
-- title:
--   Iso With: scale norm Sq
-- statement:
--   The Iso With construction uses the scale norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/TiedEMt.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/TiedEMt.lean#L22-L36

import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Rows

theorem Formalism.L2.Rows.IsoWith.scale_normSq {M A : Type} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    {e : M →ₗ[ℂ] A} {B : M → M → ℂ} (he : IsoWith e B) {t : ℂ} (ht : IsoWith (t • e) B) (hne : ∃ F, e F ≠ 0) :
    Complex.normSq t = 1 := by sorry
