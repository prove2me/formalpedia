-- Prove2me | Theorems.hex_f4.hex_4f.Thm_PositivityTheory_RgHe_LowestKTypeUnitIntegral_apply_ne_zero
-- name    : PositivityTheory.RgHe.LowestKTypeUnitIntegral.apply_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:05:21.681661+00:00
-- url     : https://prove2.me/theorems/f44f6c2c-1d81-58b0-8845-78dbaabcab5d
-- title:
--   Lowest KType Unit Integral: apply ne zero
-- statement:
--   The Lowest KType Unit Integral construction uses the apply ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/ApplyNeZero.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/ApplyNeZero.lean#L14-L26

import Definitions.hex_d8.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_OfIntegralHolds
import Definitions.hex_2e.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_ApplyNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.LowestKTypeUnitIntegral
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.MainNotions.BridgeCSchur
variable {n : ℕ}

theorem PositivityTheory.RgHe.LowestKTypeUnitIntegral.apply_ne_zero {ε' : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
    {ρ : UJ ε' → (H →L[ℂ] H)} (hirr : IsIrredOn (UJset ε') σ) {j : H' →L[ℂ] H} (hj0 : j ≠ 0)
    (hj : ∀ h : UJ ε', ∀ x, j (σ (um h) x) = ρ h (j x)) {w : H'} (hw : w ≠ 0) : j w ≠ 0 := by sorry
