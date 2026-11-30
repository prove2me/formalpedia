-- Prove2me | Theorems.hex_e3.hex_c8.Thm_P2M_GlobalTheory_PDA_Gen_coeff_zero_mul__d0f960517d6d
-- name    : P2M_GlobalTheory_PDA_Gen_coeff_zero_mul__d0f960517d6d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:57.240768+00:00
-- url     : https://prove2.me/theorems/e3c890f4-0140-56d3-a89e-3ac8e2919dec
-- title:
--   P2 M Global Theory PDA Gen coeff zero mul  d0f960517d6d: P2 M Global Theory PDA Gen coeff zero mul  d0f960517d6d
-- statement:
--   The P2 M Global Theory PDA Gen coeff zero mul  d0f960517d6d construction uses the P2 M Global Theory PDA Gen coeff zero mul  d0f960517d6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L106-L107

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

theorem P2M_GlobalTheory_PDA_Gen_coeff_zero_mul__d0f960517d6d (p q : PowerSeries B) : coeff 0 (p * q) = coeff 0 p * coeff 0 q := by sorry

alias «GlobalTheory».«PDA».«Gen».«coeff_zero_mul'» := P2M_GlobalTheory_PDA_Gen_coeff_zero_mul__d0f960517d6d
