-- Prove2me | Theorems.hex_e5.hex_14.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_det_scC
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.det_scC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:08:23.202234+00:00
-- url     : https://prove2.me/theorems/e5145a35-6412-5173-b11b-a788aeb06c1e
-- title:
--   Frame Bound From Bessel Torus: det sc C
-- statement:
--   The Frame Bound From Bessel Torus construction uses the det sc C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L103-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L103-L106

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.det_scC {P : Type*} [Fintype P] (lam : P → ℝ) : LinearMap.det (scC lam) = ∏ p, lam p ^ 2 := by sorry
