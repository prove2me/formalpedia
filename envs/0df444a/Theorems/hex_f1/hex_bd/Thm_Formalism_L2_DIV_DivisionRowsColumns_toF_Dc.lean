-- Prove2me | Theorems.hex_f1.hex_bd.Thm_Formalism_L2_DIV_DivisionRowsColumns_toF_Dc
-- name    : Formalism.L2.DIV.DivisionRowsColumns.toF_Dc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:21.356172+00:00
-- url     : https://prove2.me/theorems/f1bda6c2-0998-568c-8a00-fd0380bdddad
-- title:
--   Division Rows Columns: to F Dc
-- statement:
--   The Division Rows Columns construction uses the to F Dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean#L128-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean#L128-L128

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Theorems.hex_ec.hex_35.Thm_Formalism_MainNotions_S_ArithAx_toF
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
variable {D : D7}
attribute [instance] DivisionRowsColumns.grp DivisionRowsColumns.fin

theorem Formalism.L2.DIV.DivisionRowsColumns.toF_Dc {L : SizeData₂ D} (R : DivisionRowsColumns L) (Zs : DefSub R.A3.fam3.amb3) : (R.toF.fc Zs).Dc = R.c.face Zs := by sorry
