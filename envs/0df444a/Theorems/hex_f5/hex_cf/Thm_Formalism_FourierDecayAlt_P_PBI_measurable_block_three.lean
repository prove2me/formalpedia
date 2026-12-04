-- Prove2me | Theorems.hex_f5.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBI_measurable_block_three
-- name    : Formalism.FourierDecayAlt.P.PBI.measurable_block_three
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:13:58.422388+00:00
-- url     : https://prove2.me/theorems/f5cf117e-440d-47df-9c48-8ef8c06bc20e
-- title:
--   PBI: measurable block three
-- statement:
--   The PBI construction uses the measurable block three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L55-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L55-L67

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3 Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBI.measurable_block_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {A11 : E → Matrix (Fin j) (Fin j) ℂ} {A12 : E → Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ}
    {A13 : E → Matrix (Fin j) (Fin j) ℂ} {A21 : E → Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ} {A22 : E → B.Mat k ρ}
    {A23 : E → Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ} {A31 : E → Matrix (Fin j) (Fin j) ℂ}
    {A32 : E → Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ} {A33 : E → Matrix (Fin j) (Fin j) ℂ}
    (h11 : MS A11 x) (h12 : MS A12 x) (h13 : MS A13 x) (h21 : MS A21 x) (h22 : MS A22 x) (h23 : MS A23 x)
    (h31 : MS A31 x) (h32 : MS A32 x) (h33 : MS A33 x) :
    MS (fun y => blk3 (k := k) (j := j) (ρ := ρ) (A11 y) (A12 y) (A13 y) (A21 y) (A22 y) (A23 y) (A31 y) (A32 y)
      (A33 y)) x := by sorry
