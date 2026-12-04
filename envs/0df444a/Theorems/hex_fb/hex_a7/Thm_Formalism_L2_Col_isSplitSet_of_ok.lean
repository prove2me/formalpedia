-- Prove2me | Theorems.hex_fb.hex_a7.Thm_Formalism_L2_Col_isSplitSet_of_ok
-- name    : Formalism.L2.Col.isSplitSet_of_ok
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:18:51.178655+00:00
-- url     : https://prove2.me/theorems/fba72769-3e8e-55e4-996f-4504b0a9ac97
-- title:
--   Col: is Split Set of ok
-- statement:
--   The Col construction uses the is Split Set of ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelHost.lean#L124-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelHost.lean#L124-L133

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
variable {X : Fields} {Pr : Primes X}
open Classical

theorem Formalism.L2.Col.isSplitSet_of_ok (hPr : Pr.Ok) (u : Pr.Word) : Formalism.L2.DIV.IsSplitSet (Pr.vT u ∪ Pr.vGs) := by sorry
