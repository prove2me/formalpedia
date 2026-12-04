-- Prove2me | Theorems.hex_e9.hex_4b.Thm_GlobalTheory_GelfandCount_finiteIndex_stabSub
-- name    : GlobalTheory.GelfandCount.finiteIndex_stabSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:52:48.409626+00:00
-- url     : https://prove2.me/theorems/e94bb26f-7840-51d4-8a8b-fb5ad1bd04e6
-- title:
--   Gelfand Count: finite Index stab Sub
-- statement:
--   The Gelfand Count construction uses the finite Index stab Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GelfandPairIrreduciblePairingSymmetric.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GelfandPairIrreduciblePairingSymmetric.lean#L24-L27

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DixmierCommutantScalar
import Definitions.hex_9e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandPairSphericalVectorUnique
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandPairIrreduciblePairingSymmetric
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GelfandLine
open GlobalTheory.PRep (fixed)
open GlobalTheory GlobalTheory.GelfandCount
variable {G : Type} [Group G]

theorem GlobalTheory.GelfandCount.finiteIndex_stabSub (K : Subgroup G) (g : G)
    (h : (K.map (MulAut.conj g).toMonoidHom).relIndex K ≠ 0) :
    ((stabSub K g).subgroupOf K).FiniteIndex := by sorry
