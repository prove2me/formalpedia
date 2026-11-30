-- Prove2me | Theorems.hex_f6.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sum_154e68654664
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sum_154e68654664
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:16:37.873467+00:00
-- url     : https://prove2.me/theorems/f60fe3e9-6ce4-5b1e-a280-fa75954c9b3e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog sum 154e68654664: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog sum 154e68654664
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog sum 154e68654664 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog sum 154e68654664 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L39-L46

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sum_154e68654664 {J : Type} (s : Finset J) {f : J → MRing ι} {a : K → ℕ}
    (h : ∀ j ∈ s, IsMultiHomog (f j) a) : IsMultiHomog (∑ j ∈ s, f j) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«homog_sum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sum_154e68654664
