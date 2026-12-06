-- Prove2me | Theorems.hex_dd.hex_49.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_rdV_hM
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.rdV_hM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:59:47.425067+00:00
-- url     : https://prove2.me/theorems/dd49d7e0-fd38-5598-9fa8-fdbcf54425d4
-- title:
--   Level Point Coordinates: rd V h M
-- statement:
--   The Level Point Coordinates construction uses the rd V h M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftRuleLevelPoint.lean#L164-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftRuleLevelPoint.lean#L164-L204

import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Definitions.hex_22.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.rdV_hM (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (hj : j + 1 ≤ r)
    (z : Fin (2 * r + k + 1) → ℂ) (Dm : Set (Q.Mx k r)) (Ψ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ)
    (γ : B.Mat k (r - (j + 1))) (hj1 : 1 ≤ j) (hz : inWb k r z) (hS : Q.SmoothLev k r 0 Dm Ψ) (hZ : Z.det ≠ 0)
    (hτ : τ ≠ 0) (hγ : γ ∈ B.GV k (r - (j + 1))) (hx : x0 k r j hj Z τ γ ∈ Dm)
    (hEq : ∀ a : Fin j → ℂ,
      Ψ (nL k r j hj a * x0 k r j hj Z τ γ) = psi k r z cStd (nL k r j hj a) • Ψ (x0 k r j hj Z τ γ))
    (b : Fin j) (s : ℂ) :
    RdV (hM k r j hj (Fin.last j) b.castSucc s) Ψ (x0 k r j hj Z τ γ) =
      (s * τ * Z⁻¹ b ⟨j - 1, by omega⟩ - conj (s * τ * Z⁻¹ b ⟨j - 1, by omega⟩)) • Ψ (x0 k r j hj Z τ γ) := by sorry
