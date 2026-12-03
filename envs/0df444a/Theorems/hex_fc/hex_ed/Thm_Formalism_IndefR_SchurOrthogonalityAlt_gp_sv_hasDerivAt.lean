-- Prove2me | Theorems.hex_fc.hex_ed.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_sv_hasDerivAt
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_sv_hasDerivAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:36:47.538238+00:00
-- url     : https://prove2.me/theorems/fcedac57-eeac-5f6a-ad6c-7d7852a552f6
-- title:
--   Schur Orthogonality Alt: gp sv has Deriv At
-- statement:
--   The Schur Orthogonality Alt construction uses the gp sv has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L152-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L152-L167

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_sv_hasDerivAt {M : DSModel V S} {τ : D.what₂.Tau} {v : M.H τ}
    (hv : SmoothVec (lieAt V τ) (M.rep τ) v) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ)
    (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => M.rep τ (NormedSpace.exp (t • X)) v)
      (M.rep τ (NormedSpace.exp (t0 • X)) (dRep (M.rep τ) X v)) t0 := by sorry
