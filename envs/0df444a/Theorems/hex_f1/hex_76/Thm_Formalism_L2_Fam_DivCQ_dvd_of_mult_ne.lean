-- Prove2me | Theorems.hex_f1.hex_76.Thm_Formalism_L2_Fam_DivCQ_dvd_of_mult_ne
-- name    : Formalism.L2.Fam.DivCQ.dvd_of_mult_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:04:01.381682+00:00
-- url     : https://prove2.me/theorems/f1762172-3df0-579c-93ad-020a704213ca
-- title:
--   Div CQ: dvd of mult ne
-- statement:
--   The Div CQ construction uses the dvd of mult ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L131-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L131-L132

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

theorem Formalism.L2.Fam.DivCQ.dvd_of_mult_ne {P : HeightOneSpectrum (𝓞 D.host.E)} {I : Ideal (𝓞 D.host.E)} (h : mult P I ≠ 0) : P.asIdeal ∣ I := by sorry
