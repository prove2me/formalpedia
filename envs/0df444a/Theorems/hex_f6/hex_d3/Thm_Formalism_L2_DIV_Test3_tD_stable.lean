-- Prove2me | Theorems.hex_f6.hex_d3.Thm_Formalism_L2_DIV_Test3_tD_stable
-- name    : Formalism.L2.DIV.Test3.tD_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:26:19.677401+00:00
-- url     : https://prove2.me/theorems/f6d3e48a-df7c-503b-8edc-cb2612a7321b
-- title:
--   Test3: t D stable
-- statement:
--   The Test3 construction uses the t D stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L469-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L469-L472

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test3
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov Formalism.L2.DIV Formalism.L2.DIV.Test

theorem Formalism.L2.DIV.Test3.tD_stable (k : tD.PlI × Unit) : tB.goodF tX ≤ (tB.goodF tX).comap (tD.opI k) := by sorry
