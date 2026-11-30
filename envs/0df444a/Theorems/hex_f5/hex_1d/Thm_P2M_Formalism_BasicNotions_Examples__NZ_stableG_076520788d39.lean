-- Prove2me | Theorems.hex_f5.hex_1d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stableG_076520788d39
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_stableG_076520788d39
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:39.073232+00:00
-- url     : https://prove2.me/theorems/f51d1a3f-5389-5b1b-9983-2871bc61e61b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ stable G 076520788d39: P2 M Formalism Basic Notions Examples  NZ stable G 076520788d39
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ stable G 076520788d39 construction uses the P2 M Formalism Basic Notions Examples  NZ stable G 076520788d39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L204-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L204-L205

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__NZ_stableG_076520788d39 (V : HSp D) (π : Submodule ℂ (HG D)) : (thetaG D).IsStable V π := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«stableG» := P2M_Formalism_BasicNotions_Examples__NZ_stableG_076520788d39
