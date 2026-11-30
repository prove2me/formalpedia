-- Prove2me | Theorems.hex_e6.hex_d4.Thm_Formalism_L2_Fam_DivCQ_QpOf_g
-- name    : Formalism.L2.Fam.DivCQ.QpOf_g
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:30:26.776611+00:00
-- url     : https://prove2.me/theorems/e6d4d340-c2d9-5840-82e9-bab2cfb9c693
-- title:
--   Div CQ: Qp Of g
-- statement:
--   The Div CQ construction uses the Qp Of g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L91-L95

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

theorem Formalism.L2.Fam.DivCQ.QpOf_g (Tp : TupTied D C nch) (hf : XiRamFin Tp) (hg : XiUnrG Tp) (μ : D.what₂.Tup) (i) :
    D.host.g i ∉ QpOf Tp hf μ := by sorry
