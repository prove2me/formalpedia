-- Prove2me | Theorems.hex_e4.hex_d7.Thm_Formalism_IndefR_Cx_CxData_zetaOK_of_miUnit2
-- name    : Formalism.IndefR.Cx.CxData.zetaOK_of_miUnit2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:40:54.586142+00:00
-- url     : https://prove2.me/theorems/e4d716fe-873d-5bb5-a9cd-5fbb5f4b80ea
-- title:
--   Cx Data: zeta OK of mi Unit2
-- statement:
--   The Cx Data construction uses the zeta OK of mi Unit2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfUnitHypotheses.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfUnitHypotheses.lean#L42-L57

import Mathlib
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Definitions.hex_d9.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfUnitHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
variable {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (cv : CrdV A)

theorem Formalism.IndefR.Cx.CxData.zetaOK_of_miUnit2 {d : X.MIDat fc} (hU : X.MIUnit2 d) : X.ZetaOK (X.zetaOf d) := by sorry
