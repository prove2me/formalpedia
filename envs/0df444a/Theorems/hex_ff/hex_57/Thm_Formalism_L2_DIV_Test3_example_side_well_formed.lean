-- Prove2me | Theorems.hex_ff.hex_57.Thm_Formalism_L2_DIV_Test3_example_side_well_formed
-- name    : Formalism.L2.DIV.Test3.example_side_well_formed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:28:07.656446+00:00
-- url     : https://prove2.me/theorems/ff575c1b-3716-5ae2-8946-d81ba88e0d66
-- title:
--   Test3: example side well formed
-- statement:
--   The Test3 construction uses the example side well formed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L571-L575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L571-L575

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

theorem Formalism.L2.DIV.Test3.example_side_well_formed (P : Subgroup G3) :
    (exampleRationalFamily.side3 P 1 tZs3).WF ∧ (exampleRationalFamily.side3 P 1 tZs3).Pos ∧ (exampleRationalFamily.side3 P 1 tZs3).Proviso ∧ (exampleRationalFamily.side3 P 1 tZs3).Types := by sorry
