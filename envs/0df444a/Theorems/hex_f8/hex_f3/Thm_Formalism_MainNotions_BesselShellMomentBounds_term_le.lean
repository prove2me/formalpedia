-- Prove2me | Theorems.hex_f8.hex_f3.Thm_Formalism_MainNotions_BesselShellMomentBounds_term_le
-- name    : Formalism.MainNotions.BesselShellMomentBounds.term_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:19.883429+00:00
-- url     : https://prove2.me/theorems/f8f30f75-2099-5183-8417-f869df282d6c
-- title:
--   Bessel Shell Moment Bounds: term le
-- statement:
--   The Bessel Shell Moment Bounds construction uses the term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L826-L887
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L826-L887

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
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}

theorem Formalism.MainNotions.BesselShellMomentBounds.term_le {Ch Cg dist K : ℝ} {A : ℕ} {T T' : ℕ} {b : ℝ} (hK0 : 0 ≤ K) (X : BData D Ch Cg T T' b dist)
    (γ : Point D.host.E (D.R.rS + 1)) (hγ : IsBPt D T T' γ) (Wl : D.what₂.Tau → ℝ) (hWl : ∀ v, 0 ≤ Wl v)
    (hO : ∀ v, ENNReal.ofReal (wLoc D v γ ^ 2 * (1 + dLoc D v γ) ^ A * nLoc D T T' v γ * Wl v) *
        orbSq (X.L v) (X.f v) (turnPt (ptLoc D v γ)) ≤
      ENNReal.ofReal (K * max 1 (1 / absV D v (Gglob D T T' γ)) ^ A) * jNorm2 (X.L v) (X.f v) (X.μsec v)) :
    ENNReal.ofReal (wPt D γ * ptWeightG D (rhoReal D) T T' γ.1 * ∏ v, Wl v) * JSqRot D X γ ≤
      ENNReal.ofReal (wPt D γ)⁻¹ * (ENNReal.ofReal (K ^ Fintype.card D.what₂.Tau) * jSqG D X) := by sorry
