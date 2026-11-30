-- Prove2me | Theorems.hex_f7.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_mem_tensorFock_of_coeffs
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.mem_tensorFock_of_coeffs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:09:36.858159+00:00
-- url     : https://prove2.me/theorems/f79e0259-2794-5942-998a-b36296b96421
-- title:
--   TRGap: mem tensor Fock of coeffs
-- statement:
--   The TRGap construction uses the mem tensor Fock of coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemTensorFockOfCoeffs.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemTensorFockOfCoeffs.lean#L146-L149

import Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_78.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBasic
import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {N : Type*} [AddCommGroup N] [Module ℂ N]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.mem_tensorFock_of_coeffs {S : Submodule ℂ N} {y : TensorProduct ℂ N (Fock n)}
    (hy : ∀ s, tcoef ((fockBasis n).coord s) y ∈ S) : y ∈ tensFock S := by sorry
