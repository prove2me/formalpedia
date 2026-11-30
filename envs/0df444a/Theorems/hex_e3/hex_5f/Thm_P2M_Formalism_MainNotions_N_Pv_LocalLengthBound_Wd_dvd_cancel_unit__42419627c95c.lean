-- Prove2me | Theorems.hex_e3.hex_5f.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_Wd_dvd_cancel_unit__42419627c95c
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_Wd_dvd_cancel_unit__42419627c95c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:54:12.159581+00:00
-- url     : https://prove2.me/theorems/e35f9e43-6bc5-51db-aaec-c4fc03028a98
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound Wd dvd cancel unit  42419627c95c: P2 M Formalism Main Notions N Pv Local Length Bound Wd dvd cancel unit  42419627c95c
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound Wd dvd cancel unit  42419627c95c construction uses the P2 M Formalism Main Notions N Pv Local Length Bound Wd dvd cancel unit  42419627c95c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/DvdOfDvdImage.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/DvdOfDvdImage.lean#L28-L37

import Mathlib
import Definitions.hex_82.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_DvdOfDvdImage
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Wd
open PowerSeries
variable {O LL : Type} [CommRing O] [IsDomain O] [Field LL] [Algebra O LL]
  (hinj : Function.Injective (algebraMap O LL)) (l : O)
  (ψ : PowerSeries O →+* PowerSeries LL) (hψC : ∀ o : O, ψ (PowerSeries.C o) = PowerSeries.C (algebraMap O LL o))
  (u : PowerSeries LL) (hu : IsUnit u) (hψ : ψ (PowerSeries.X + PowerSeries.C l) = PowerSeries.X * u)
include hinj hψC hu hψ
omit hinj hψC hψ

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_Wd_dvd_cancel_unit__42419627c95c {k : ℕ} {f : PowerSeries LL} (h : PowerSeries.X ^ k ∣ u * f) :
    PowerSeries.X ^ k ∣ f := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«Wd».«dvd_cancel_unit'» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_Wd_dvd_cancel_unit__42419627c95c
