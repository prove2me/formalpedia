-- Prove2me | Theorems.hex_e8.hex_63.Thm_Formalism_IndefR_SchurOrthogonalityAlt_hasDerivAt_ker
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.hasDerivAt_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:18:43.423167+00:00
-- url     : https://prove2.me/theorems/e863da27-fa6a-5706-8703-e48ab8b096ea
-- title:
--   Schur Orthogonality Alt: has Deriv At ker
-- statement:
--   The Schur Orthogonality Alt construction uses the has Deriv At ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L137-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L137-L143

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.hasDerivAt_ker {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (Z m : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Φ (NormedSpace.exp (u • -Z) * m))
      (fderiv ℝ Φ (NormedSpace.exp (t • -Z) * m) (NormedSpace.exp (t • -Z) * -Z * m)) t := by sorry
