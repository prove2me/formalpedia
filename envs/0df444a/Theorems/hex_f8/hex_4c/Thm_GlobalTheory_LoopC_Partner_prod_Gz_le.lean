-- Prove2me | Theorems.hex_f8.hex_4c.Thm_GlobalTheory_LoopC_Partner_prod_Gz_le
-- name    : GlobalTheory.LoopC.Partner.prod_Gz_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:38:01.483136+00:00
-- url     : https://prove2.me/theorems/f84caf62-f923-5378-a118-79da885ecb85
-- title:
--   Partner: prod Gz le
-- statement:
--   The Partner construction uses the prod Gz le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeProdReal.lean#L43-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeProdReal.lean#L43-L103

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.LoopC.Partner.prod_Gz_le {b C B T T' : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (hr : 1 ≤ D.R.rS) (hT : 1 ≤ T * T') (hB : T * T' ≤ B)
    (Z : GramM D) :
    ∏ τ, Gz D T T' Z τ ≤ (B * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2) ^ D.R.f * sizeZ D b C Z ^ 2 := by sorry
