-- Prove2me | Theorems.hex_db.hex_ff.Thm_Formalism_L2_DIV_NumDatum_hP_eq_hArt
-- name    : Formalism.L2.DIV.NumDatum.hP_eq_hArt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:06:23.809613+00:00
-- url     : https://prove2.me/theorems/dbff3942-4780-5bca-ad02-4e0972b274c4
-- title:
--   Num Datum: h P eq h Art
-- statement:
--   The Num Datum construction uses the h P eq h Art property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/Numbers.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/Numbers.lean#L121-L126

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_eb.hex_8a.Def_Formalism_LogFactorialIndices_StatementSize
import Definitions.hex_08.hex_e5.Def_Formalism_QuotientMetricDivisors_TheoremDivIneqRowsShift
import Definitions.hex_c8.hex_cb.Def_Formalism_MirabolicMackeyTheory_StatementT
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)

theorem Formalism.L2.DIV.NumDatum.hP_eq_hArt (p : ℕ) : N.hP p = hArt N.H.toHostRaw p := by sorry
