-- Prove2me | Theorems.hex_fe.hex_34.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_integ
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.integ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:35:38.806876+00:00
-- url     : https://prove2.me/theorems/fe34d653-29dd-5f96-824e-ce0bbd8e3a0c
-- title:
--   Level Expansions: integ
-- statement:
--   The Level Expansions construction uses the integ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L305-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L305-L350

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {O LL : Type*} [CommRing O] [Field LL] [Algebra O LL] {A Z : Type*}
  (ev : Z → A → PowerSeries LL)
variable {ev}

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.integ {yU yD : Z → PowerSeries LL} (HU : Dv ev O yU) (HD : Dv ev O yD) {zU zD : Z}
    {u u' : PowerSeries LL} (hyU : yU zU = X * u) (hu : IsUnit u) (hyD : yD zD = X * u')
    (hu' : IsUnit u') {δ : LL} (hδ : δ ≠ 0) (hUD : yU zD = yD zD + C δ) (a : A) (x a₂ : LL)
    (h b B : ℕ) (hb : b ≤ h) (hU : ∀ i, i + b < h → coeff i (ev zU a) = 0)
    (hD : ∀ i < h + B, coeff i (ev zD a) = x * coeff i ((C a₂ * yU zD * yD zD) ^ h)) :
    ∀ k < B, ∃ o : O, algebraMap O LL o = x * a₂ ^ h * (b.choose k : LL) * δ ^ (b - k) := by sorry
