-- Prove2me | Theorems.hex_f3.hex_79.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_isHCTypeW_cjI
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.isHCTypeW_cjI
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:44.182242+00:00
-- url     : https://prove2.me/theorems/f3794183-fb3a-41b3-8852-8951e1cc2c52
-- title:
--   Frame Bound From Bessel Torus: is HCType W cj I
-- statement:
--   The Frame Bound From Bessel Torus construction uses the is HCType W cj I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L130-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L130-L145

import Definitions.hex_be.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TrD
import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.isHCTypeW_cjI (hκ : 0 < κ) (hτ : 0 < τ) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    {u : Fin k → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : Mx k r → (H →L[ℂ] H)} (h : IsHCTypeW k r z u π) :
    IsHCTypeW k r ((τ : ℂ) • z) u (fun x => π (cjI k r κ τ x)) := by sorry
