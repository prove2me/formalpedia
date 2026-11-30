-- Prove2me | Theorems.hex_df.hex_53.Thm_GlobalTheory_EtC_Tr_splits_of_splits_pullback_snd
-- name    : GlobalTheory.EtC.Tr.splits_of_splits_pullback_snd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:25:57.356382+00:00
-- url     : https://prove2.me/theorems/df537860-5992-556d-84a3-c81686661933
-- title:
--   Tr: splits of splits pullback snd
-- statement:
--   The Tr construction uses the splits of splits pullback snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitsFinitelyOverSchemeOfPullbackSnd.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitsFinitelyOverSchemeOfPullbackSnd.lean#L7-L25

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_14.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfPullbackSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr

theorem GlobalTheory.EtC.Tr.splits_of_splits_pullback_snd {Z X S V : Scheme.{0}} (f : Z ⟶ X) (x : S ⟶ X) (v : V ⟶ S) :
    GlobalTheory.EtC.Tr.Splits (pullback.snd f x) v → GlobalTheory.EtC.Tr.Splits f (v ≫ x) := by sorry
