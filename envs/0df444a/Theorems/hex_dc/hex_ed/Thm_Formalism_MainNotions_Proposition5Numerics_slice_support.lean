-- Prove2me | Theorems.hex_dc.hex_ed.Thm_Formalism_MainNotions_Proposition5Numerics_slice_support
-- name    : Formalism.MainNotions.Proposition5Numerics.slice_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T01:04:00.70802+00:00
-- url     : https://prove2.me/theorems/dcede3f9-62a3-5077-974a-3a83b0bdbbef
-- title:
--   Proposition5 Numerics: slice support
-- statement:
--   The Proposition5 Numerics construction uses the slice support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L78-L81

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (T : Set ι) (F : MvPolynomial (ι × Fin n) R)

theorem Formalism.MainNotions.Proposition5Numerics.slice_support (M mo' : ι × Fin n →₀ ℕ) (h : mo' ∈ (sliceT T F M).support) :
    ∃ mo ∈ F.support, offT T mo = M ∧ onT T mo = mo' := by sorry
