-- Prove2me | Theorems.hex_f3.hex_b8.Thm_PositivityTheory_RgJS_HomogeneousSumBound_entry_le
-- name    : PositivityTheory.RgJS.HomogeneousSumBound.entry_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:05.316822+00:00
-- url     : https://prove2.me/theorems/f3b8485e-0340-5fad-ae60-d6f998e8b00d
-- title:
--   Homogeneous Sum Bound: entry le
-- statement:
--   The Homogeneous Sum Bound construction uses the entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PolynomialGeometricSums/HomogeneousSumBound.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PolynomialGeometricSums/HomogeneousSumBound.lean#L35-L53

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d2.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PolynomialGeometricSums_HomogeneousSumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.HomogeneousSumBound

theorem PositivityTheory.RgJS.HomogeneousSumBound.entry_le (hG : HGen) {m m' : ℕ} (α : Fin m → ℂ) (A : ℝ) (hA : 0 < A) (hα : ∀ i, ‖α i‖ ≤ A)
    (l : Fin m' → ℕ) (i j : Fin m') :
    ‖hZ ((l j : ℤ) - j + i) α‖ ≤ ((l j + m' + 1 : ℕ) : ℝ) ^ m * A ^ l j * max A A⁻¹ ^ m' := by sorry
