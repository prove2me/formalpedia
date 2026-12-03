-- Prove2me | Theorems.hex_e3.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx6_signed_double_expansion_block11
-- name    : Formalism.FourierDecayAlt.P.Qx6.signed_double_expansion_block11
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:37:55.966073+00:00
-- url     : https://prove2.me/theorems/e3ff35fe-fc98-4a3d-a4da-63c677934db9
-- title:
--   Qx6: signed double expansion block11
-- statement:
--   The Qx6 construction uses the signed double expansion block11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2044-L2071
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2044-L2071

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}

theorem Formalism.FourierDecayAlt.P.Qx6.signed_double_expansion_block11 (ho : IsOpen (UU Dc)) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ) :
    (∑ w : Fin (mdim k r L), ∑ w' : Fin (mdim k r L), ∑ x : Fin (mdim k r L), ∑ x' : Fin (mdim k r L),
      if w ≠ w' ∧ x ≠ x' then (((sg2 w w' * sg2 x x' : ℤ) : ℂ) * (xv k r z' L x' * xbv k r z' L w')) •
        (mulB E L ho (aYb z L w) * (mulB E L ho (aY z L x) *
          mB E L ho (skip2 (min w w') (max w w')) (skip2 (min x x') (max x x')) (uC k r L Y - 1))) else 0) =
      -tB E L ho z z' Y 1 1 := by sorry
