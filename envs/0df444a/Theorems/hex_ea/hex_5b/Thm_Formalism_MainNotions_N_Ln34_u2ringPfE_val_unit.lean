-- Prove2me | Theorems.hex_ea.hex_5b.Thm_Formalism_MainNotions_N_Ln34_u2ringPfE_val_unit
-- name    : Formalism.MainNotions.N.Ln34.u2ringPfE_val_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:33:51.327939+00:00
-- url     : https://prove2.me/theorems/ea5bd335-aeb4-58c1-9df7-bf310d93afa7
-- title:
--   Ln34: u2ring Pf E val unit
-- statement:
--   The Ln34 construction uses the u2ring Pf E val unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfEMkAeval.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfEMkAeval.lean#L28-L40

import Mathlib
import Definitions.hex_10.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfDMain
import Definitions.hex_58.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfEMkAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
local notation "mkI" y => Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y)

theorem Formalism.MainNotions.N.Ln34.u2ringPfE_val_unit {y c : O} (hy : y ∈ IsLocalRing.maximalIdeal O) {F : PowerSeries O}
    (hF : IsUnit (PowerSeries.constantCoeff F)) (hc : (mkI y) F = (mkI y) (PowerSeries.C c)) :
    IsUnit c := by sorry
