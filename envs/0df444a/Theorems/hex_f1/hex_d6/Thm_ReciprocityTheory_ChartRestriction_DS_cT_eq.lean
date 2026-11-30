-- Prove2me | Theorems.hex_f1.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_cT_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.cT_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:02:41.448473+00:00
-- url     : https://prove2.me/theorems/f1d63c59-fa75-53d2-bdc0-c6d5afb897e7
-- title:
--   DS: c T eq
-- statement:
--   The DS construction uses the c T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/MeasurableEmbeddingUpqMat.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/MeasurableEmbeddingUpqMat.lean#L166-L167

import Definitions.hex_c6.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQ
import Definitions.hex_61.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_MeasurableEmbeddingUpqMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ} {P Q : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.cT_eq (A : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) : Formalism.UG.cT (starRingEnd ℂ) A = Aᴴ := by sorry
