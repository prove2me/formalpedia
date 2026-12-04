-- Prove2me | Theorems.hex_e6.hex_55.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_col_in
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf.col_in
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:19:23.837193+00:00
-- url     : https://prove2.me/theorems/e655402c-1396-5290-8271-799ecfcc75b7
-- title:
--   Cmp Zero Pf: col in
-- statement:
--   The Cmp Zero Pf construction uses the col in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactZeroHolds.lean#L138-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactZeroHolds.lean#L138-L164

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Definitions.hex_89.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactZeroHolds
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
  {Bs : Fin k → Fin (2 * r + k + 1) → ℂ} (hB : Q.IsFrameOf k r [z] Bs)
  {X : B.Mat k r} (hX : X ∈ JfS.lieOf (UWset k r z))
include hz hT hB hX

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf.col_in (w : Fin (2 * r + k + 1) → ℂ) :
    X *ᵥ w = ∑ a, herm (Hpk k r) (X *ᵥ w) (Bs a) • Bs a := by sorry
