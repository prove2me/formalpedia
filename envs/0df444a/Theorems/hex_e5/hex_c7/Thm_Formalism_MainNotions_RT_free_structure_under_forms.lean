-- Prove2me | Theorems.hex_e5.hex_c7.Thm_Formalism_MainNotions_RT_free_structure_under_forms
-- name    : Formalism.MainNotions.RT.free_structure_under_forms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:45.8818+00:00
-- url     : https://prove2.me/theorems/e5c7cd47-5aa3-5bfc-a559-fa8bb87f2dbb
-- title:
--   RT: free structure under forms
-- statement:
--   The RT construction uses the free structure under forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LemmaBSecondBranchOfLength.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LemmaBSecondBranchOfLength.lean#L60-L63

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Classical

theorem Formalism.MainNotions.RT.free_structure_under_forms (D : D7) (u : D.what₂.Word) : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.FormsCompatible D u ∧ product_first_zeroth_parts.admS D u → Nonempty (product_first_zeroth_parts.FreeT D u) := by sorry
