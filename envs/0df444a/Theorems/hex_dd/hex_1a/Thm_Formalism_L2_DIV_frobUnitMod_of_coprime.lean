-- Prove2me | Theorems.hex_dd.hex_1a.Thm_Formalism_L2_DIV_frobUnitMod_of_coprime
-- name    : Formalism.L2.DIV.frobUnitMod_of_coprime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:30:36.536826+00:00
-- url     : https://prove2.me/theorems/dd1a98b7-75e5-5e2e-b8f1-55f2b54c5b0e
-- title:
--   DIV: frob Unit Mod of coprime
-- statement:
--   The DIV construction uses the frob Unit Mod of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/Numbers.lean#L89-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/Numbers.lean#L89-L109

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

theorem Formalism.L2.DIV.frobUnitMod_of_coprime {M p : ℕ} (h : Nat.Coprime p M) : frobUnitMod M p = ZMod.unitOfCoprime p h := by sorry
