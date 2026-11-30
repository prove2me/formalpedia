-- Prove2me | Theorems.hex_f6.hex_de.Thm_UpperTheory_Gal_TP_Loc_srcGood
-- name    : UpperTheory.Gal.TP.Loc.srcGood
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:25:14.392551+00:00
-- url     : https://prove2.me/theorems/f6de49ed-6d00-54ef-9bfd-bbe310c74c58
-- title:
--   Loc: src Good
-- statement:
--   The Loc construction uses the src Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SatakeLifts/SrcGood.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SatakeLifts/SrcGood.lean#L9-L30

import Mathlib
import Definitions.hex_42.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_PairOfLiftAlt
import Definitions.hex_ae.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacTwistMapSurjective
import Definitions.hex_49.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTransposeInvTranspose
import Definitions.hex_9b.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_SrcGood
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL UpperTheory.Gal.TP.Loc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.Gal.TP.Loc.srcGood :
    UpperTheory.Gal.TP.Loc.SrcGood := by sorry
