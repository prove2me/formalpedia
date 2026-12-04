-- Prove2me | Theorems.hex_df.hex_20.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_cp_pow
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf.cp_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:18:24.003556+00:00
-- url     : https://prove2.me/theorems/df205c1a-fd58-5e29-a99e-e55e0ce2ba8f
-- title:
--   Cmp Zero Pf: cp pow
-- statement:
--   The Cmp Zero Pf construction uses the cp pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactZeroHolds.lean#L247-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactZeroHolds.lean#L247-L266

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Definitions.hex_89.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactZeroHolds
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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf.cp_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ j, 1 ≤ j → j ≤ m → M.charpoly.coeff (m - j) = 0) : M ^ m = 0 := by sorry
