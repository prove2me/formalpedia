-- Prove2me | Theorems.hex_ed.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_X_mem_comap_killBlocksBelow_iff_a7510e6abe4d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_X_mem_comap_killBlocksBelow_iff_a7510e6abe4d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:15:29.819883+00:00
-- url     : https://prove2.me/theorems/ed7a390a-4ebe-5a5b-8f82-8d614f286b5f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg X mem comap kill Blocks Below iff a7510e6abe4d: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg X mem comap kill Blocks Below iff a7510e6abe4d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg X mem comap kill Blocks Below iff a7510e6abe4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L137-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L137-L143

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_X_mem_comap_killBlocksBelow_iff_a7510e6abe4d {V : Ideal (MRing ι)} {j : ℕ} (hj : j < Fintype.card K)
    (i : ι ((Fintype.equivFin K).symm ⟨j, hj⟩)) :
    (X ⟨(Fintype.equivFin K).symm ⟨j, hj⟩, i⟩ : MRing ι) ∈ V.comap (killBlocksBelow j) ↔
      (X ⟨(Fintype.equivFin K).symm ⟨j, hj⟩, i⟩ : MRing ι) ∈ V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenHeightsNonneg».«X_mem_comap_killBlocksBelow_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_X_mem_comap_killBlocksBelow_iff_a7510e6abe4d
