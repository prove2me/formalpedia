-- Prove2me | Theorems.hex_f6.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_exists_rel_09a8bbb3f88f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_exists_rel_09a8bbb3f88f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:25:07.182197+00:00
-- url     : https://prove2.me/theorems/f6f21d24-b5e8-5645-a8c7-2ebacb79d459
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point exists rel 09a8bbb3f88f: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point exists rel 09a8bbb3f88f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point exists rel 09a8bbb3f88f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point exists rel 09a8bbb3f88f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L224-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L224-L283

import Mathlib
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_exists_rel_09a8bbb3f88f (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0) {t : Ω}
    (ht : IsIntegral (chartRingZ y c) t) {A B : MRing ι} {δ : K → ℕ} (hA : IsMultiHomog A δ)
    (hB : IsMultiHomog B δ) (htB : t * aeval y B = aeval y A) :
    ∃ (N : K → ℕ) (n : ℕ) (c' : ℕ → MRing ι),
      (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ N k) * A ^ n +
        ∑ j ∈ Finset.range n, c' j * A ^ j * B ^ (n - j) ∈ mCoordIdeal y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionOrderAtPoint».«exists_rel» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_exists_rel_09a8bbb3f88f
