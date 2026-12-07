-- Prove2me | Theorems.hex_e7.hex_52.Thm_GlobalTheory_ExtValueGroup_exists_eq_of_sum_eq_zero
-- name    : GlobalTheory.ExtValueGroup.exists_eq_of_sum_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:40:14.403436+00:00
-- url     : https://prove2.me/theorems/e7527d42-1dfe-5c3a-a866-19884fe66e61
-- title:
--   Ext Value Group: exists eq of sum eq zero
-- statement:
--   The Ext Value Group construction uses the exists eq of sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogAbsoluteValueRational.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogAbsoluteValueRational.lean#L34-L49

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.ExtValueGroup

theorem GlobalTheory.ExtValueGroup.exists_eq_of_sum_eq_zero {K ι : Type} [Field K] (w : AbsoluteValue K ℝ)
    (hw : ∀ x y, w (x + y) ≤ max (w x) (w y)) (f : ι → K) (s : Finset ι) (hs : s.Nonempty)
    (hf : ∀ j ∈ s, f j ≠ 0) (h0 : ∑ j ∈ s, f j = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ w (f i) = w (f j) := by sorry
