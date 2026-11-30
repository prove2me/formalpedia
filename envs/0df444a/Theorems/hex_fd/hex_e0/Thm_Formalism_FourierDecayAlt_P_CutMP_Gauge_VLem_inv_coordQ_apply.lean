-- Prove2me | Theorems.hex_fd.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_inv_coordQ_apply
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.inv_coordQ_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:49:15.491011+00:00
-- url     : https://prove2.me/theorems/fde0fc58-0ec3-5f5a-8a46-c006ca0ba220
-- title:
--   VLem: inv coord Q apply
-- statement:
--   The VLem construction uses the inv coord Q apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeVLem.lean#L218-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeVLem.lean#L218-L236

import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_63.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGRawSmooth
import Definitions.hex_eb.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeVLem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.inv_coordQ_apply (v : M.Var r) (hv : ∀ x ∈ MA.Qset r TT, MA.coordE v x ≠ 0) (q : MA.Qp r TT) :
    ((Ring.inverse (MA.coordQ (TT := TT) v) : MA.SmQ r TT) : MA.Qp r TT → ℂ) q = (MA.coordE v q.1)⁻¹ := by sorry
