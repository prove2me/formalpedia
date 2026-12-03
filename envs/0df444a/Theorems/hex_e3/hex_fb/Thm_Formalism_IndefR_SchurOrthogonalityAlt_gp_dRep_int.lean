-- Prove2me | Theorems.hex_e3.hex_fb.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_dRep_int
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_dRep_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:23.252152+00:00
-- url     : https://prove2.me/theorems/e3fb9e0e-cfc5-5443-9ec1-48e08e442300
-- title:
--   Schur Orthogonality Alt: gp d Rep int
-- statement:
--   The Schur Orthogonality Alt construction uses the gp d Rep int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L405-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L405-L460

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_dRep_int (M : DSModel V S) (τ : D.what₂.Tau) {Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ}
    (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : X ∈ lieAt V τ) {G : PI.UpqRep.UJ (M.ε τ) → M.H τ} (hG : Continuous G)
    (hG' : Continuous fun h => dRep (M.rep τ) X (G h))
    (hsv : ∀ h, SmoothVec (lieAt V τ) (M.rep τ) (G h)) :
    dRep (M.rep τ) X (∫ h, Φ (PI.UpqRep.umat h) • G h ∂(PI.UpqRep.muG (M.ε τ))) =
      ∫ h, Φ (PI.UpqRep.umat h) • dRep (M.rep τ) X (G h) ∂(PI.UpqRep.muG (M.ε τ)) := by sorry
