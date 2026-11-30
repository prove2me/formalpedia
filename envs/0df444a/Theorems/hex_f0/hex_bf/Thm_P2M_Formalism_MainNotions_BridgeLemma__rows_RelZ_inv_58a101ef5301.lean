-- Prove2me | Theorems.hex_f0.hex_bf.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RelZ_inv_58a101ef5301
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_RelZ_inv_58a101ef5301
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:19:27.661571+00:00
-- url     : https://prove2.me/theorems/f0bfbafb-749e-5719-88a6-c02cb8ffe6dd
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Rel Z inv 58a101ef5301: P2 M Formalism Main Notions Bridge Lemma  rows Rel Z inv 58a101ef5301
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Rel Z inv 58a101ef5301 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Rel Z inv 58a101ef5301 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L178-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L178-L196

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_RelZ_inv_58a101ef5301 {Z Z₂ : GramM D} (h : ZEquiv Z Z₂) (hZ : RelZ D Z) : RelZ D Z₂ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_RelZ_inv» := P2M_Formalism_MainNotions_BridgeLemma__rows_RelZ_inv_58a101ef5301
