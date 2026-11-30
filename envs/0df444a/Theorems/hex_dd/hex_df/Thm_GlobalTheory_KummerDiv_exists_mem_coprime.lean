-- Prove2me | Theorems.hex_dd.hex_df.Thm_GlobalTheory_KummerDiv_exists_mem_coprime
-- name    : GlobalTheory.KummerDiv.exists_mem_coprime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:51:25.005111+00:00
-- url     : https://prove2.me/theorems/dddfeca9-aaf1-52cf-bde8-3914ed2ee58d
-- title:
--   Kummer Div: exists mem coprime
-- statement:
--   The Kummer Div construction uses the exists mem coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAffineCurveDivisorUnitDecomposition.lean#L63-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAffineCurveDivisorUnitDecomposition.lean#L63-L72

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_fe.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupDedekindAlgClosedDivisibleStatement
import Definitions.hex_38.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SteinitzPiIdealsLinearEquivOfClassGroupProd
import Definitions.hex_18.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAffineCurveDivisorUnitDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.KummerDiv
variable {B : Type} [CommRing B] [IsDedekindDomain B]

theorem GlobalTheory.KummerDiv.exists_mem_coprime {I : Ideal B} (hI : I ≠ ⊥) (f : B) (h : I ⊔ Ideal.span {f} = ⊤) :
    ∃ g ∈ I, g ≠ 0 ∧ IsCoprime f g := by sorry
