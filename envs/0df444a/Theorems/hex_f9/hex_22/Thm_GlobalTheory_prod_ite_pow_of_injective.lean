-- Prove2me | Theorems.hex_f9.hex_22.Thm_GlobalTheory_prod_ite_pow_of_injective
-- name    : GlobalTheory.prod_ite_pow_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:08:30.090551+00:00
-- url     : https://prove2.me/theorems/f922e048-ddd0-5e81-b000-2049a0213840
-- title:
--   Global Theory: prod ite pow of injective
-- statement:
--   The Global Theory construction uses the prod ite pow of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicSectionLocalOrder.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicSectionLocalOrder.lean#L35-L50

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_02.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicSectionLocalOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory
open Classical

theorem GlobalTheory.prod_ite_pow_of_injective {X : Type} {r : ℕ} {P : Fin r → X} (hP : Function.Injective P)
    (x : X) (a : ℂ) (m : Fin r → ℕ) (n : ℕ) (hm : ∀ j, P j = x → n = m j)
    (hn0 : x ∉ Set.range P → n = 0) :
    (∏ k, if P k = x then a ^ m k else 1) = a ^ n := by sorry
