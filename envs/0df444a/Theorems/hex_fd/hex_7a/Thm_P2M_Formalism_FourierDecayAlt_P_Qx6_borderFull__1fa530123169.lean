-- Prove2me | Theorems.hex_fd.hex_7a.Thm_P2M_Formalism_FourierDecayAlt_P_Qx6_borderFull__1fa530123169
-- name    : P2M_Formalism_FourierDecayAlt_P_Qx6_borderFull__1fa530123169
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:23.9635+00:00
-- url     : https://prove2.me/theorems/fd7aad9e-43f8-52a9-beb9-910df35cd1d9
-- title:
--   P2 M Formalism Fourier Decay Alt P Qx6 border Full  1fa530123169: P2 M Formalism Fourier Decay Alt P Qx6 border Full  1fa530123169
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Qx6 border Full  1fa530123169 construction uses the P2 M Formalism Fourier Decay Alt P Qx6 border Full  1fa530123169 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1319-L1358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1319-L1358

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
variable {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} {E : Fin n → Fin n → A} {e es : Fin n} {v : Fin m → Fin n}

theorem P2M_Formalism_FourierDecayAlt_P_Qx6_borderFull__1fa530123169 (hB : BorderFull) (hE : GlRel E) (hv : IsBorder e es v) (u : ℂ) :
    qminor E (bE e (bS v es)) (bE e (bS v es)) u =
        Tm E (u - (m : ℂ) - 1) es es * qminor E v v (u - 1) * Tm E u e e
        - (∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
            (E es (v x) * qminor E (v ∘ skip1 w) (v ∘ skip1 x) (u - 1) * Tm E u e e * E (v w) es))
        - (∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
            (Tm E (u - (m : ℂ) - 1) es es * E (v w) e * qminor E (v ∘ skip1 w) (v ∘ skip1 x) (u - 2) * E e (v x)))
        - (∑ w : Fin m, ∑ w' : Fin m, ∑ x : Fin m, ∑ x' : Fin m,
            if w ≠ w' ∧ x ≠ x' then ((sg2 w w' * sg2 x x' : ℤ) : A) *
              (E (v w) e * E es (v x) *
                qminor E (v ∘ skip2 (min w w') (max w w')) (v ∘ skip2 (min x x') (max x x')) (u - 2) *
                E e (v x') * E (v w') es)
            else 0)
        + (((-1 : ℤ) ^ (m + 1) : ℤ) : A) * (E es e * qminor E (bE e v) (bS v es) (u - 1))
        + ∑ w : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + 1 + m) : ℤ) : A) *
            (E (v w) e * qminor E (Fin.snoc (α := fun _ => Fin n) (v ∘ skip1 w) es ∘ Fin.cast (by
                have := w.isLt; omega)) v (u - 1) * E e es) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Qx6».«borderFull'» := P2M_Formalism_FourierDecayAlt_P_Qx6_borderFull__1fa530123169
