-- Prove2me | Theorems.hex_de.hex_9c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_dvd_iff_map_eq_zero
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.dvd_iff_map_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:40.284474+00:00
-- url     : https://prove2.me/theorems/de9c7fc4-33ff-5023-b594-a8b06897554c
-- title:
--   Cont D: dvd iff map eq zero
-- statement:
--   The Cont D construction uses the dvd iff map eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L11-L32

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.dvd_iff_map_eq_zero {ϖ : O} (hϖ : Irreducible ϖ) (f : O⟦X⟧) :
    C ϖ ∣ f ↔ f.map (IsLocalRing.residue O) = 0 := by sorry
