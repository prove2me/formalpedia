-- Prove2me | Theorems.hex_ec.hex_84.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Xsp_eq_33b2aaaaadf9
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Xsp_eq_33b2aaaaadf9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:58:29.377214+00:00
-- url     : https://prove2.me/theorems/ec846ef6-a858-5b37-b114-e0144adcf3e3
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3eqv Xsp eq 33b2aaaaadf9: P2 M Formalism Main Notions Bridge Lemma  c3eqv Xsp eq 33b2aaaaadf9
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3eqv Xsp eq 33b2aaaaadf9 construction uses the P2 M Formalism Main Notions Bridge Lemma  c3eqv Xsp eq 33b2aaaaadf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L86-L90

import Definitions.hex_27.hex_df.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PairsModuloNormFixedQuadruple
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
variable {T : E} (F : LFlag S r T)

theorem P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Xsp_eq_33b2aaaaadf9 : Xsp F = Xflag F r := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3eqv_Xsp_eq» := P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Xsp_eq_33b2aaaaadf9
