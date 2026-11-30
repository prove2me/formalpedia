-- Prove2me | Theorems.hex_fe.hex_86.Thm_Formalism_IndefR_SchurOrthogonalityAlt_expS_mem
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.expS_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:39:46.240441+00:00
-- url     : https://prove2.me/theorems/fe866dcc-6667-56fe-90c9-1fae004d45f0
-- title:
--   Schur Orthogonality Alt: exp S mem
-- statement:
--   The Schur Orthogonality Alt construction uses the exp S mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L93-L97

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem Formalism.IndefR.SchurOrthogonalityAlt.expS_mem (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Zᴴ * Jm ε + Jm ε * Z = 0) (t : ℝ) :
    inUJ ε (NormedSpace.exp (t • Z)) := by sorry
