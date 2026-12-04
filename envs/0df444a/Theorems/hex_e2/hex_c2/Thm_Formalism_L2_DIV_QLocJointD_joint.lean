-- Prove2me | Theorems.hex_e2.hex_c2.Thm_Formalism_L2_DIV_QLocJointD_joint
-- name    : Formalism.L2.DIV.QLocJointD.joint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:49:55.231492+00:00
-- url     : https://prove2.me/theorems/e2c207f8-8b2e-586f-bcb6-59b496564d4a
-- title:
--   QLoc Joint D: joint
-- statement:
--   The QLoc Joint D construction uses the joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/QLocTied.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/QLocTied.lean#L235-L237

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.DIV
open QLoc
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem Formalism.L2.DIV.QLocJointD.joint {B : PlacesOverCommonPrime D.host} {Tp : TupTied D C nch} {Z : DivX D} (h : QLocJointD B Tp Z) : QLocJoint Tp Z := by sorry
