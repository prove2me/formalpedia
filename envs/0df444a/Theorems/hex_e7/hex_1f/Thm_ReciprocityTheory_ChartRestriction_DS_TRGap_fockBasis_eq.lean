-- Prove2me | Theorems.hex_e7.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_fockBasis_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.fockBasis_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:55:13.362505+00:00
-- url     : https://prove2.me/theorems/e71fe609-c488-5761-8bdb-b3b53dce7a0f
-- title:
--   TRGap: fock Basis eq
-- statement:
--   The TRGap construction uses the fock Basis eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysDiagSingle.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysDiagSingle.lean#L12-L23

import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.fockBasis_eq (S : Finset (Fin (n * n))) :
    fockBasis n S = ExteriorAlgebra.ιMulti ℂ S.card
      (fun i => Pi.single (finProdFinEquiv.symm (S.orderEmbOfFin rfl i)) (1 : ℂ)) := by sorry
