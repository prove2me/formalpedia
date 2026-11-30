-- Prove2me | Theorems.hex_dc.hex_05.Thm_PositivityTheory_RgHe3_CommutantSmoothMaps_dS_map
-- name    : PositivityTheory.RgHe3.CommutantSmoothMaps.dS_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:30:51.967064+00:00
-- url     : https://prove2.me/theorems/dc05b0bd-15a2-587e-a1a7-a16de72f38a2
-- title:
--   Commutant Smooth Maps: d S map
-- statement:
--   The Commutant Smooth Maps construction uses the d S map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CommutantLemma/CommutantHolds.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CommutantLemma/CommutantHolds.lean#L30-L41

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_51.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CommutantLemma_CommutantHolds
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS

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
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.CommutantSmoothMaps
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem PositivityTheory.RgHe3.CommutantSmoothMaps.dS_map (hρ : IsURepOn (UJset ε) ρ) (T : H →L[ℂ] H) (hT : ∀ g ∈ UJset ε, Commute T (ρ g))
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) {v : H} (hv : IsSmoothVecU ε ρ v) :
    dS ρ X (T v) = T (dS ρ X v) := by sorry
