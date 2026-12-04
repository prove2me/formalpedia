-- Prove2me | Theorems.hex_ff.hex_3b.Thm_GlobalTheory_SplitUnram_absNorm_span_invol
-- name    : GlobalTheory.SplitUnram.absNorm_span_invol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:23:15.775636+00:00
-- url     : https://prove2.me/theorems/ff3bc9f5-fdaa-553f-8baa-135d0715dbe6
-- title:
--   Split Unram: abs Norm span invol
-- statement:
--   The Split Unram construction uses the abs Norm span invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AbsNormSpanInvol.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AbsNormSpanInvol.lean#L11-L16

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open GlobalTheory GlobalTheory.SplitUnram
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.SplitUnram.absNorm_span_invol (s : 𝓞 E →+* 𝓞 E) (hs : ∀ x, s (s x) = x) (a : 𝓞 E) :
    Ideal.absNorm (Ideal.span {s a}) = Ideal.absNorm (Ideal.span {a}) := by sorry
