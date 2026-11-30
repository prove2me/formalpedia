-- Prove2me | Theorems.hex_ea.hex_7e.Thm_Formalism_L2_Indef_IndefRows_Qpart_decomp
-- name    : Formalism.L2.Indef.IndefRows.Qpart_decomp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:35:55.622911+00:00
-- url     : https://prove2.me/theorems/ea7eb6d1-991b-496e-8263-8a38b4251c84
-- title:
--   Indef Rows: Qpart decomp
-- statement:
--   The Indef Rows construction uses the Qpart decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefUse.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefUse.lean#L162-L164

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_bc.hex_5b.Def_Formalism_JacquetSubsetSums_SeparationTR
import Definitions.hex_5d.hex_c4.Def_Formalism_DivisorInequality_StatementObj
import Definitions.hex_39.hex_1b.Def_Formalism_QuotientMetricDivisors_DivIntoDualShift
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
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
open Formalism Formalism.L2 Formalism.L2.Indef
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Indef.IndefRows
variable {Bs : DefBase K} {Df : DefSide Bs} (S : IndefRows Df)
include S

theorem Formalism.L2.Indef.IndefRows.Qpart_decomp (wf : Df.WF) (t : Bs.Tup) : iSupIndep (S.Qpart t) ∧ (⨆ p, S.Qpart t p) = ⊤ := by sorry
