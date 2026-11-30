-- Prove2me | Theorems.hex_f4.hex_a0.Thm_GlobalTheory_Semicont_exists_comp_comp_eq_of_projective
-- name    : GlobalTheory.Semicont.exists_comp_comp_eq_of_projective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:43:56.394671+00:00
-- url     : https://prove2.me/theorems/f4a01434-72c3-5567-b280-51d727d7aa9c
-- title:
--   Semicont: exists comp comp eq of projective
-- statement:
--   The Semicont construction uses the exists comp comp eq of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L125-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L125-L139

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

theorem GlobalTheory.Semicont.exists_comp_comp_eq_of_projective (g : M₁ →ₗ[R] M₂) [Module.Projective R M₂]
    [Module.Projective R (M₂ ⧸ LinearMap.range g)] : ∃ s : M₂ →ₗ[R] M₁, g ∘ₗ s ∘ₗ g = g := by sorry
