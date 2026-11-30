-- Prove2me | Theorems.hex_df.hex_7a.Thm_GlobalTheory_LKCount_dcMulRight_mk
-- name    : GlobalTheory.LKCount.dcMulRight_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:10.167461+00:00
-- url     : https://prove2.me/theorems/df7a639a-6e66-533f-b17f-0a9c4368e55f
-- title:
--   LKCount: dc Mul Right mk
-- statement:
--   The LKCount construction uses the dc Mul Right mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassMapConj.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassMapConj.lean#L76-L78

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerMassMapConj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCount
variable {H : Type} [Group H]

theorem GlobalTheory.LKCount.dcMulRight_mk (A B : Subgroup H) (s x : H) :
    dcMulRight A B s (DoubleCoset.mk A (B.map (MulAut.conj s).toMonoidHom) x) =
      DoubleCoset.mk A B (x * s) := by sorry
