-- Prove2me | Theorems.hex_fb.hex_a5.Thm_ReciprocityTheory_Coh_ProcyclicCohomology_exists_cocycle
-- name    : ReciprocityTheory.Coh.ProcyclicCohomology.exists_cocycle
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T10:51:32.325808+00:00
-- url     : https://prove2.me/theorems/fba5f582-300c-4fc6-88d2-2259891c6d21
-- title:
--   Procyclic Cohomology: exists cocycle
-- statement:
--   The Procyclic Cohomology construction uses the exists cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GroupCohomology/ModelComparisonDegreeZeroBijective.lean#L87-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GroupCohomology/ModelComparisonDegreeZeroBijective.lean#L87-L147

import Definitions.hex_81.hex_8f.Def_ReciprocityTheory_GroupCohomology_MemZpowersQuot
import Definitions.hex_5b.hex_38.Def_ReciprocityTheory_GroupCohomology_FiniteLevel
import Definitions.hex_21.hex_b2.Def_ReciprocityTheory_GroupCohomology_ModelComparisonDegreeZeroBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open ReciprocityTheory.Coh.ProcyclicCohomology
open ReciprocityTheory.Gal Topology
open scoped Pointwise
universe u
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem ReciprocityTheory.Coh.ProcyclicCohomology.exists_cocycle [CompactSpace G] (M : TRep R G) [DiscreteTopology M.V] {s : G}
    (hc : ∀ a b : G, a * b = b * a) (hs : Dense (Subgroup.zpowers s : Set G))
    (hidx : ∀ k : ℕ, 0 < k → ∃ W : Subgroup G, IsOpen (W : Set G) ∧ W.index = k)
    (m : M.V) (hk : ∃ k : ℕ, 0 < k ∧ k • m = 0) : ∃ c ∈ Z1 M.rho, c s = m := by sorry
