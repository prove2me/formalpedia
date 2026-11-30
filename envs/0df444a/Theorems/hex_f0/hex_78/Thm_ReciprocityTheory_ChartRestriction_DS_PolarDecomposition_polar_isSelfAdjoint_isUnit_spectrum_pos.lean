-- Prove2me | Theorems.hex_f0.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_PolarDecomposition_polar_isSelfAdjoint_isUnit_spectrum_pos
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarDecomposition.polar_isSelfAdjoint_isUnit_spectrum_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T00:45:14.335639+00:00
-- url     : https://prove2.me/theorems/f0783fb9-1dc8-4f03-93ba-f48107374a89
-- title:
--   Polar Decomposition: polar is Self Adjoint is Unit spectrum pos
-- statement:
--   The Polar Decomposition construction uses the polar is Self Adjoint is Unit spectrum pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/AnalyticVectors/PolarJmConjTranspose.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/AnalyticVectors/PolarJmConjTranspose.lean#L111-L116

import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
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
open scoped Matrix.Norms.L2Operator ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PolarDecomposition

theorem ReciprocityTheory.ChartRestriction.DS.PolarDecomposition.polar_isSelfAdjoint_isUnit_spectrum_pos {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    IsSelfAdjoint (gᴴ * g) ∧ IsUnit (gᴴ * g) ∧ ∀ x ∈ spectrum ℝ (gᴴ * g), 0 < x := by sorry
