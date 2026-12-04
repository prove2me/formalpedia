-- Prove2me | Theorems.hex_e0.hex_6d.Thm_PositivityTheory_CW_WeightedRepresentationMul_wrep_sum
-- name    : PositivityTheory.CW.WeightedRepresentationMul.wrep_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:54.766741+00:00
-- url     : https://prove2.me/theorems/e06de690-41ef-5207-b25a-937710e34387
-- title:
--   Weighted Representation Mul: wrep sum
-- statement:
--   The Weighted Representation Mul construction uses the wrep sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/DerivativeContinuity.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/DerivativeContinuity.lean#L96-L98

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_bd.hex_ae.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_DerivativeContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.WeightedRepresentationMul
variable {n : ℕ}
variable {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem PositivityTheory.CW.WeightedRepresentationMul.wrep_sum {ι : Type} (s : Finset ι) (g : ι → Module.End ℂ (kfin ε σ)) (h : ∀ i ∈ s, WRep ε σ (g i)) :
    WRep ε σ (∑ i ∈ s, g i) := by sorry
