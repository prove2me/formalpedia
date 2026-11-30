-- Prove2me | Theorems.hex_dd.hex_ee.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_trunc_pull
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.trunc_pull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:49.622314+00:00
-- url     : https://prove2.me/theorems/ddee2025-8e3d-5169-8033-d25adf78605f
-- title:
--   XDivisibility Of Actions: trunc pull
-- statement:
--   The XDivisibility Of Actions construction uses the trunc pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L281-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L281-L287

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.trunc_pull (B : Base O) {ell j M g sig : ℕ} (hj : j ≤ ell) (hT : B.Trunc j M g sig)
    (t a : ℕ) (h : (B.ℓ - 1) * a ≤ B.ℓ * t) : ∃ x : PowerSeries O,
      B.lc ^ sig * ((⇑B.φ)^[ell] X) ^ t - B.lc ^ a * x ∈ Ideal.span {B.ff' ell j M g} := by sorry
