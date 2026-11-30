-- Prove2me | Theorems.hex_e2.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_genSub_le_perpPerp
-- name    : ReciprocityTheory.ChartRestriction.DS.UnitB.genSub_le_perpPerp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:56:50.641158+00:00
-- url     : https://prove2.me/theorems/e2e593bb-8777-504b-9e1e-b968b0293fcd
-- title:
--   Unit B: gen Sub le perp Perp
-- statement:
--   The Unit B construction uses the gen Sub le perp Perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L128-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L128-L140

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.UnitB.genSub_le_perpPerp (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (V : Submodule ℂ D) :
    genSub E V ≤ perpPerp ε σ V := by sorry
