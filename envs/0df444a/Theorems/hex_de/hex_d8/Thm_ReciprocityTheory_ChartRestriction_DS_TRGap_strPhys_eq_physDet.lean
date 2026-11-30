-- Prove2me | Theorems.hex_de.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_strPhys_eq_physDet
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.strPhys_eq_physDet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:41:45.657451+00:00
-- url     : https://prove2.me/theorems/ded842c2-19ed-5468-bb35-f869f66f252a
-- title:
--   TRGap: str Phys eq phys Det
-- statement:
--   The TRGap construction uses the str Phys eq phys Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DetOneSubEqSumMinors.lean#L86-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DetOneSubEqSumMinors.lean#L86-L118

import Definitions.hex_44.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteFfMapsTo
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Definitions.hex_3f.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DetOneSubEqSumMinors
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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.strPhys_eq_physDet (k : Matrix (Fin n) (Fin n) ℂ) : strPhys ε k = physDet ε k := by sorry
