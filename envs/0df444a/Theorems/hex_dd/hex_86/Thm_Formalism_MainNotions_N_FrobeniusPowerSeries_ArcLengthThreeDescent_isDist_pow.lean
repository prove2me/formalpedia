-- Prove2me | Theorems.hex_dd.hex_86.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_isDist_pow
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.isDist_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:28:14.748189+00:00
-- url     : https://prove2.me/theorems/dd867656-9135-520c-a64a-65c7bed5e852
-- title:
--   Arc Length Three Descent: is Dist pow
-- statement:
--   The Arc Length Three Descent construction uses the is Dist pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsDistPow.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsDistPow.lean#L16-L19

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_b8.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsDistPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.isDist_pow {g : O⟦X⟧} (hg : IsDist g) (k : ℕ) : IsDist (g ^ k) := by sorry
