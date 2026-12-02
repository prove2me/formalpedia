-- Prove2me | Theorems.hex_f1.hex_eb.Thm_Formalism_L2_Fam_DivCQ_qvOf_char
-- name    : Formalism.L2.Fam.DivCQ.qvOf_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:29:53.607238+00:00
-- url     : https://prove2.me/theorems/f1ebda58-2af8-5988-90bc-28637ae9553c
-- title:
--   Div CQ: qv Of char
-- statement:
--   The Div CQ construction uses the qv Of char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L108-L112

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem Formalism.L2.Fam.DivCQ.qvOf_char (Tp : TupTied D C nch) (hf : XiRamFin Tp) (hd : QDegOne Tp) (μ : D.what₂.Tup) (v : QPlOf Tp μ) :
    ∃ p ∈ QpOf Tp hf μ, p.Prime ∧ qvOf Tp μ v = p := by sorry
