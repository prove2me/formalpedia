-- Prove2me | Theorems.hex_e6.hex_85.Thm_GlobalTheory_HermFrame_extTrace_eq_sum_of_eq_one
-- name    : GlobalTheory.HermFrame.extTrace_eq_sum_of_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:12:10.335478+00:00
-- url     : https://prove2.me/theorems/e685b3ef-7bce-5322-bd3e-0ca4447e21fe
-- title:
--   Herm Frame: ext Trace eq sum of eq one
-- statement:
--   The Herm Frame construction uses the ext Trace eq sum of eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChgFromBlocksEqOne.lean#L104-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChgFromBlocksEqOne.lean#L104-L121

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChgFromBlocksEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.HermFrame
open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {m l n : Type} [Fintype m] [Fintype l] [Fintype n] [DecidableEq m]
  [DecidableEq l] [DecidableEq n]

theorem GlobalTheory.HermFrame.extTrace_eq_sum_of_eq_one {K : E → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : E}
    (h : MContDiffAt 1 K z) (hp : ∀ᶠ x in 𝓝 z, (K x).PosDef) (h1 : K z = 1) (ξ η : E) :
    extTrace K z ξ η = kappa * ∑ a : m, ∑ b : l,
      mdel K z ξ (Sum.inl a) (Sum.inr b) * star (mdel K z η (Sum.inl a) (Sum.inr b)) := by sorry
