-- Prove2me | Theorems.hex_fb.hex_ea.Thm_P2M_Formalism_MainNotions_BridgeLemma__norm_T_pos_5991ddfe38a1
-- name    : P2M_Formalism_MainNotions_BridgeLemma__norm_T_pos_5991ddfe38a1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:00:00.69194+00:00
-- url     : https://prove2.me/theorems/fbea8aad-76f6-5b8e-8f86-ee43708b3c2a
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  norm T pos 5991ddfe38a1: P2 M Formalism Main Notions Bridge Lemma  norm T pos 5991ddfe38a1
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  norm T pos 5991ddfe38a1 construction uses the P2 M Formalism Main Notions Bridge Lemma  norm T pos 5991ddfe38a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L64-L66

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)

theorem P2M_Formalism_MainNotions_BridgeLemma__norm_T_pos_5991ddfe38a1 (u : D.what₂.Word) : 1 ≤ NT D u := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«norm_T_pos» := P2M_Formalism_MainNotions_BridgeLemma__norm_T_pos_5991ddfe38a1
