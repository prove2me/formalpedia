-- Prove2me | Theorems.hex_fd.hex_47.Thm_GlobalTheory_EisM_HeckeRel_depletedCuspEigenform_primePow_mul_shift
-- name    : GlobalTheory.EisM.HeckeRel.depletedCuspEigenform_primePow_mul_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:56:48.024906+00:00
-- url     : https://prove2.me/theorems/fd4760c3-9053-5fe9-8d69-e71ed6b5163e
-- title:
--   Hecke Rel: depleted Cusp Eigenform prime Pow mul shift
-- statement:
--   The Hecke Rel construction uses the depleted Cusp Eigenform prime Pow mul shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedCuspEigenformHeckeRelations.lean#L88-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedCuspEigenformHeckeRelations.lean#L88-L129

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.HeckeRel
variable {k N : ℕ} {χ : DirichletCharacter ℂ N} {g : ℕ → ℂ}

theorem GlobalTheory.EisM.HeckeRel.depletedCuspEigenform_primePow_mul_shift (h : Prim k N χ g) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∀ a d : ℕ, g (p ^ a) * g (p ^ (a + d)) =
      ∑ i ∈ Finset.range (a + 1), (χ p * (p : ℂ) ^ (k - 1)) ^ i * g (p ^ (2 * a + d - 2 * i)) := by sorry
