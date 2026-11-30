-- Prove2me | Theorems.hex_df.hex_30.Thm_Formalism_MainNotions_Inhab_TieHyp_lats_zero
-- name    : Formalism.MainNotions.Inhab.TieHyp.lats_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:07.669001+00:00
-- url     : https://prove2.me/theorems/df309a7a-c6f1-5aa1-afb2-9ad429819956
-- title:
--   Tie Hyp: lats zero
-- statement:
--   The Tie Hyp construction uses the lats zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L89-L91

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.MainNotions.Inhab.TieHyp
variable {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {kapI : KapI} {ep : ℕ → ℕ} (H : TieHyp gatT L0 kapI ep)
  (K : G.Consts) (Cr : ℝ) (Λ : LatIn D)

theorem Formalism.MainNotions.Inhab.TieHyp.lats_zero (w : D.what₂.places.Pl) :
    G.LatticeLengthsAtPlace (H.Gx K Cr (LatIn.zero D)) (H.Gy K Cr (LatIn.zero D)) K w := by sorry
