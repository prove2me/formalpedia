-- Prove2me | Theorems.hex_df.hex_69.Thm_Formalism_ExponentWindows_E_LC_levelCond_dvd
-- name    : Formalism.ExponentWindows.E.LC.levelCond_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:04:04.330442+00:00
-- url     : https://prove2.me/theorems/df694a79-53da-4ed6-a68e-ce5b78af9a68
-- title:
--   LC: level Cond dvd
-- statement:
--   The LC construction uses the level Cond dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L144-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L144-L170

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {r : ℕ}

theorem Formalism.ExponentWindows.E.LC.levelCond_dvd (ϖ : O) (hϖ : Irreducible ϖ) {d : ℕ} {p : PowerSeries O}
    (hp : UnitDist ϖ d p) (H b : ℕ) (k : Kind) (V : Submodule O (Fin r → O))
    (y : Fin r → PowerSeries O) (h : LevelCond ϖ p H b k V y) (g : (Fin r → O) →ₗ[O] O)
    (hg : k = Kind.up → ∀ v ∈ V, g v = 0) : p ^ H ∣ linExt g y := by sorry
