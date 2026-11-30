-- Prove2me | Theorems.hex_fa.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_mem_of_hasDerivAt
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership.mem_of_hasDerivAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:13:40.286555+00:00
-- url     : https://prove2.me/theorems/fad84a63-0185-48a7-9862-063a2c6eefb1
-- title:
--   Capelli Closure Membership: mem of has Deriv At
-- statement:
--   The Capelli Closure Membership construction uses the mem of has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/CapVal.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/CapVal.lean#L74-L78

import Definitions.hex_c3.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapValA
import Definitions.hex_aa.hex_b7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapVal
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {V : Submodule ℂ D} {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership.mem_of_hasDerivAt {K : Submodule ℂ H} (hK : IsClosed (K : Set H)) {f : ℝ → H} {f' : H}
    (hf : HasDerivAt f f' 0) (hm : ∀ t, f t ∈ K) : f' ∈ K := by sorry
