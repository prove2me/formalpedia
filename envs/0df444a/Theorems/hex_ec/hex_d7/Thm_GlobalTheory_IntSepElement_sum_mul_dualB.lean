-- Prove2me | Theorems.hex_ec.hex_d7.Thm_GlobalTheory_IntSepElement_sum_mul_dualB
-- name    : GlobalTheory.IntSepElement.sum_mul_dualB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:43.647536+00:00
-- url     : https://prove2.me/theorems/ecd7c9a1-234f-5c29-b5bc-3ed7e3c7aa73
-- title:
--   Int Sep Element: sum mul dual B
-- statement:
--   The Int Sep Element construction uses the sum mul dual B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSepDiscr.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSepDiscr.lean#L46-L57

import Mathlib
import Definitions.hex_1b.hex_c5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeIntCut
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_2e.hex_e3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanDirAlg
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSepDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open GlobalTheory GlobalTheory.IntSepElement
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.IntSepElement.sum_mul_dualB : ∑ i, integralBasis E i * dualB E i = 1 := by sorry
