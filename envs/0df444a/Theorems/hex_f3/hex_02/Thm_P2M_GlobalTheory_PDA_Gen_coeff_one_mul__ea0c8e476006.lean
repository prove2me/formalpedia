-- Prove2me | Theorems.hex_f3.hex_02.Thm_P2M_GlobalTheory_PDA_Gen_coeff_one_mul__ea0c8e476006
-- name    : P2M_GlobalTheory_PDA_Gen_coeff_one_mul__ea0c8e476006
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:55.808059+00:00
-- url     : https://prove2.me/theorems/f3024a43-26e1-57b6-a5ae-a271f5eccd22
-- title:
--   P2 M Global Theory PDA Gen coeff one mul  ea0c8e476006: P2 M Global Theory PDA Gen coeff one mul  ea0c8e476006
-- statement:
--   The P2 M Global Theory PDA Gen coeff one mul  ea0c8e476006 construction uses the P2 M Global Theory PDA Gen coeff one mul  ea0c8e476006 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L109-L112

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]

theorem P2M_GlobalTheory_PDA_Gen_coeff_one_mul__ea0c8e476006 (p q : PowerSeries B) :
    coeff 1 (p * q) = coeff 1 p * coeff 0 q + coeff 0 p * coeff 1 q := by sorry

alias «GlobalTheory».«PDA».«Gen».«coeff_one_mul'» := P2M_GlobalTheory_PDA_Gen_coeff_one_mul__ea0c8e476006
