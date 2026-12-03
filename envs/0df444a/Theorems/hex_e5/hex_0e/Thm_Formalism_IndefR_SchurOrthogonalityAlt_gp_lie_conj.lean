-- Prove2me | Theorems.hex_e5.hex_0e.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_lie_conj
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_lie_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:36:36.24619+00:00
-- url     : https://prove2.me/theorems/e50e3a10-a0a0-56b7-9c43-64d1a3dc5da3
-- title:
--   Schur Orthogonality Alt: gp lie conj
-- statement:
--   The Schur Orthogonality Alt construction uses the gp lie conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L638-L656
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L638-L656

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_lie_conj {τ : D.what₂.Tau} {g g' : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hg : g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) (hgg' : g * g' = 1)
    {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) : g' * X * g ∈ lieAt V τ := by sorry
