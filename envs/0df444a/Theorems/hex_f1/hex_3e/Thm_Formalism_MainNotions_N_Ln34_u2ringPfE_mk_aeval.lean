-- Prove2me | Theorems.hex_f1.hex_3e.Thm_Formalism_MainNotions_N_Ln34_u2ringPfE_mk_aeval
-- name    : Formalism.MainNotions.N.Ln34.u2ringPfE_mk_aeval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:33:50.862465+00:00
-- url     : https://prove2.me/theorems/f13e02ad-78f3-598b-966a-e3fa4cb9958a
-- title:
--   Ln34: u2ring Pf E mk aeval
-- statement:
--   The Ln34 construction uses the u2ring Pf E mk aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfEMkAeval.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfEMkAeval.lean#L42-L53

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

theorem Formalism.MainNotions.N.Ln34.u2ringPfE_mk_aeval {x y : O} {P : PowerSeries O} (hP : (mkI x) P = (mkI x) (PowerSeries.C y))
    (E : Polynomial O) :
    (mkI x) (Polynomial.aeval P E) = (mkI x) (PowerSeries.C (E.eval y)) := by sorry
