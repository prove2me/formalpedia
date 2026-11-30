-- Prove2me | Theorems.hex_e5.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ConjugationHaarMap_phi_closedEmb
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.ConjugationHaarMap.phi_closedEmb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:28:59.934036+00:00
-- url     : https://prove2.me/theorems/e53cf512-cc56-5d73-afeb-06154910433b
-- title:
--   Conjugation Haar Map: phi closed Emb
-- statement:
--   The Conjugation Haar Map construction uses the phi closed Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/HaarMap.lean#L48-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/HaarMap.lean#L48-L74

import Definitions.hex_84.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ClosedSubgroupsStatement
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_cf.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.ConjugationHaarMap
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.ConjugationHaarMap.phi_closedEmb (ε : Fin (2 * r + k + 1) → Bool) (P : Mat k r) (hP : IsUnit P.det) :
    IsClosedEmbedding
      (fun g : Formalism.REAL.UJ ε => ((P⁻¹ * Formalism.MainNotions.S.umat g * P : Mat k r) : Mt k r)) := by sorry
