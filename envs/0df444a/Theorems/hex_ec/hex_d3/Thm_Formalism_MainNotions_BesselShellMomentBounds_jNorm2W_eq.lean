-- Prove2me | Theorems.hex_ec.hex_d3.Thm_Formalism_MainNotions_BesselShellMomentBounds_jNorm2W_eq
-- name    : Formalism.MainNotions.BesselShellMomentBounds.jNorm2W_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:53:06.776553+00:00
-- url     : https://prove2.me/theorems/ecd39b83-7e28-5998-9f6d-a867737dbb5a
-- title:
--   Bessel Shell Moment Bounds: j Norm2 W eq
-- statement:
--   The Bessel Shell Moment Bounds construction uses the j Norm2 W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1403-L1411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1403-L1411

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.Frames
variable {k r : ℕ}

theorem Formalism.MainNotions.BesselShellMomentBounds.jNorm2W_eq (L : LocBessel k r) (F : Mx k r → (L.Wq →L[ℂ] L.Wp)) (μsec) (φ : (Fin r → ℂ) × ℂ → ℂ) :
    jNorm2W L F μsec φ = ∫⁻ p, ENNReal.ofReal (‖φ p‖ ^ 2 * dens L F μsec p) := by sorry
