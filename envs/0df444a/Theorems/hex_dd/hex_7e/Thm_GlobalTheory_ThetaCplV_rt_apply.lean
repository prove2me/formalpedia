-- Prove2me | Theorems.hex_dd.hex_7e.Thm_GlobalTheory_ThetaCplV_rt_apply
-- name    : GlobalTheory.ThetaCplV.rt_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:30:22.559823+00:00
-- url     : https://prove2.me/theorems/dd7e735b-1195-554a-874d-26e19c46600d
-- title:
--   Theta Cpl V: rt apply
-- statement:
--   The Theta Cpl V construction uses the rt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFundamentalDomainMulRight.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFundamentalDomainMulRight.lean#L31-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_ee.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitian
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaCplV
open scoped ComplexConjugate
open GlobalTheory.ThetaFacCompl
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {Gr : Type*} [Group Gr]

theorem GlobalTheory.ThetaCplV.rt_apply {G : Type*} [Group G] (K : Subgroup G) (k : K) (f : G → ℂ) (x : G) :
    rt K k f x = f (x * k) := by sorry

attribute [defeq] GlobalTheory.ThetaCplV.rt_apply
