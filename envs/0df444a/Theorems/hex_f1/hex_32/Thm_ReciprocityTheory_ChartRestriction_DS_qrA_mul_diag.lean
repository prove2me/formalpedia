-- Prove2me | Theorems.hex_f1.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_mul_diag
-- name    : ReciprocityTheory.ChartRestriction.DS.qrA_mul_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:03:01.913795+00:00
-- url     : https://prove2.me/theorems/f13282d3-4e46-56d2-82d6-e4f5f0d4d1eb
-- title:
--   DS: qr A mul diag
-- statement:
--   The DS construction uses the qr A mul diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/QrMapMeasurableSetImage.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/QrMapMeasurableSetImage.lean#L59-L67

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.qrA_mul_diag {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) (i : Fin N) : (A * B) i i = A i i * B i i := by sorry
