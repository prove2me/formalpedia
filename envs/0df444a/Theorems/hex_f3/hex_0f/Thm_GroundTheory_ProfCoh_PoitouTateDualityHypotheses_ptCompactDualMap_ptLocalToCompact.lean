-- Prove2me | Theorems.hex_f3.hex_0f.Thm_GroundTheory_ProfCoh_PoitouTateDualityHypotheses_ptCompactDualMap_ptLocalToCompact
-- name    : GroundTheory.ProfCoh.PoitouTateDualityHypotheses.ptCompactDualMap_ptLocalToCompact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:08:32.953613+00:00
-- url     : https://prove2.me/theorems/f30f78e0-9e0f-56a8-b7f2-77e8f14445d3
-- title:
--   Poitou Tate Duality Hypotheses: pt Compact Dual Map pt Local To Compact
-- statement:
--   The Poitou Tate Duality Hypotheses construction uses the pt Compact Dual Map pt Local To Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/General.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/General.lean#L109-L115

import Mathlib
import Definitions.hex_ac.hex_dd.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Abstract
import Definitions.hex_d8.hex_4b.Def_GroundTheory_ProfiniteCohomology_PoitouTate_General
import Theorems.hex_c0.hex_55.Thm_GroundTheory_ProfCoh_PoitouTateHypotheses_ptCompactDualMap_ptLocalToCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G) [Fintype ι]
  {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (t : compactCohomologyRes φ D 3 →+ ZMod n)
  (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
open GroundTheory.ProfCoh.PoitouTateDualityHypotheses
variable {φ D t inv} (P : PoitouTateDualityHypotheses φ D t inv)
omit [NeZero n]
include P

theorem GroundTheory.ProfCoh.PoitouTateDualityHypotheses.ptCompactDualMap_ptLocalToCompact {r s : ℕ} (h : r + s = 2) (h' : r + 1 + s = 3)
    (ξ : ∀ v, cohomology (Rep.res (φ v).toMonoidHom M) r) :
    ptCompactDualMap φ D M t h' ((ptLocalToCompact φ M r).hom ξ) = ptLocalDualMap φ D M inv h ξ := by sorry
