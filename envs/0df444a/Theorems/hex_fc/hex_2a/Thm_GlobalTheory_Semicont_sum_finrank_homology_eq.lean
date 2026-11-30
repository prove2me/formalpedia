-- Prove2me | Theorems.hex_fc.hex_2a.Thm_GlobalTheory_Semicont_sum_finrank_homology_eq
-- name    : GlobalTheory.Semicont.sum_finrank_homology_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:07:05.353375+00:00
-- url     : https://prove2.me/theorems/fc2ae53c-85ee-57a1-93ef-0b162f0371c7
-- title:
--   Semicont: sum finrank homology eq
-- statement:
--   The Semicont construction uses the sum finrank homology eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L454-L486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L454-L486

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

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
open CategoryTheory Limits
universe v u₁ u₂

theorem GlobalTheory.Semicont.sum_finrank_homology_eq {k : Type u₁} [Field k] {ι : Type*} {c : ComplexShape ι}
    [c.EulerCharSigns] (K : HomologicalComplex (ModuleCat.{v} k) c)
    [∀ i, Module.Finite k (K.X i)] (s : Finset ι) (hs : ∀ i ∉ s, IsZero (K.X i)) :
    ∑ i ∈ s, (c.χ i : ℤ) * finrank k (K.homology i) = ∑ i ∈ s, (c.χ i : ℤ) * finrank k (K.X i) := by sorry
