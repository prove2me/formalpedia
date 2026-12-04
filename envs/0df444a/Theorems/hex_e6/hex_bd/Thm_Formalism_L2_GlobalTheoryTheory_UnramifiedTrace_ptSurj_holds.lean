-- Prove2me | Theorems.hex_e6.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_ptSurj_holds
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.ptSurj_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:26:57.636486+00:00
-- url     : https://prove2.me/theorems/e6bdcae8-0125-54ce-bde9-a1f5b2a3a223
-- title:
--   Unramified Trace: pt Surj holds
-- statement:
--   The Unramified Trace construction uses the pt Surj holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DUPt0FOfVals.lean#L149-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DUPt0FOfVals.lean#L149-L164

import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 1000000

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.ptSurj_holds (T : Forms0 D u) : PtSurj T := by sorry
