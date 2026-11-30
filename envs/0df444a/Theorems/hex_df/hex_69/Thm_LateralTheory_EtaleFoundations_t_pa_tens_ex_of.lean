-- Prove2me | Theorems.hex_df.hex_69.Thm_LateralTheory_EtaleFoundations_t_pa_tens_ex_of
-- name    : LateralTheory.EtaleFoundations.t_pa_tens_ex_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:33.010044+00:00
-- url     : https://prove2.me/theorems/df69f820-fd83-5122-a436-b4f2cdfc0eaa
-- title:
--   Etale Foundations: t pa tens ex of
-- statement:
--   The Etale Foundations construction uses the t pa tens ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaTensExPf.lean#L164-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaTensExPf.lean#L164-L166

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_42.hex_c5.Def_Development_EtaleCohomology_TateTwists_TPairAssocPf
import Definitions.hex_68.hex_78.Def_Development_EtaleCohomology_TateTwists_TPaTensExPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.t_pa_tens_ex_of : t_pa_tens_ex := by sorry
