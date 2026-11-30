-- Prove2me | Theorems.hex_f4.hex_d4.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_Sep_ext
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.Sep.ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:49.726482+00:00
-- url     : https://prove2.me/theorems/f4d4f80c-d3ac-5966-b3bb-b01c7a5e97d5
-- title:
--   Sep: ext
-- statement:
--   The Sep construction uses the ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/SepIffInjective.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/SepIffInjective.lean#L12-L13

import Mathlib
import Definitions.hex_5f.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_SepIffInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {O R K : Type*} [CommRing O] [CommRing R] [CommRing K] [Algebra O R] [Algebra O K]

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.Sep.ext {Y : Set (R →ₐ[O] K)} (h : Sep Y) {a b : R} (hab : ∀ y ∈ Y, y a = y b) : a = b := by sorry
