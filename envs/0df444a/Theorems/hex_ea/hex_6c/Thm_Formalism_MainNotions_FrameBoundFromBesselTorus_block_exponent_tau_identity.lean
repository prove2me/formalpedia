-- Prove2me | Theorems.hex_ea.hex_6c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_block_exponent_tau_identity
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.block_exponent_tau_identity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:30:40.244983+00:00
-- url     : https://prove2.me/theorems/ea6cdaa9-1b7a-4063-9cb4-a2e3c1efbfae
-- title:
--   Frame Bound From Bessel Torus: block exponent tau identity
-- statement:
--   The Frame Bound From Bessel Torus construction uses the block exponent tau identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BlockExponentKappaIdentity.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BlockExponentKappaIdentity.lean#L130-L134

import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Definitions.hex_81.hex_5f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockExponentKappaIdentity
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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.block_exponent_tau_identity (m k' s' : ℕ) :
    2 * (2 * (s' + 1) * (2 * m + k' + s')) = ∑ i ∈ range (s' + 1), 4 * (2 * (m + i) + k') := by sorry
