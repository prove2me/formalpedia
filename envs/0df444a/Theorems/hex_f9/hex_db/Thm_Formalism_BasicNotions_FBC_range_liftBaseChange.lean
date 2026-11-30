-- Prove2me | Theorems.hex_f9.hex_db.Thm_Formalism_BasicNotions_FBC_range_liftBaseChange
-- name    : Formalism.BasicNotions.FBC.range_liftBaseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:30:41.438568+00:00
-- url     : https://prove2.me/theorems/f9dbefd2-9037-585f-bfe7-f3f73f1739f1
-- title:
--   FBC: range lift Base Change
-- statement:
--   The FBC construction uses the range lift Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L210-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L210-L224

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing

theorem Formalism.BasicNotions.FBC.range_liftBaseChange {A : Type*} [CommRing A] (O : Type*) [CommRing O] [Algebra A O]
    {X W : Type*} [AddCommGroup X] [Module A X] [AddCommGroup W] [Module A W] [Module O W]
    [IsScalarTower A O W] (l : X →ₗ[A] W) :
    LinearMap.range (l.liftBaseChange O) = Submodule.span O (Set.range l) := by sorry
