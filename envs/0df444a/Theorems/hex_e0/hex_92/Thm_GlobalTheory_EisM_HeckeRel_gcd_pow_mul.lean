-- Prove2me | Theorems.hex_e0.hex_92.Thm_GlobalTheory_EisM_HeckeRel_gcd_pow_mul
-- name    : GlobalTheory.EisM.HeckeRel.gcd_pow_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:57:20.329442+00:00
-- url     : https://prove2.me/theorems/e0929779-6a04-5ca9-9ada-8b437260aece
-- title:
--   Hecke Rel: gcd pow mul
-- statement:
--   The Hecke Rel construction uses the gcd pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedCuspEigenformHeckeRelations.lean#L170-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedCuspEigenformHeckeRelations.lean#L170-L180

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

theorem GlobalTheory.EisM.HeckeRel.gcd_pow_mul {p a b m' n' : ℕ} (hp : p.Prime) (hm' : ¬ p ∣ m') (hn' : ¬ p ∣ n') :
    Nat.gcd (p ^ a * m') (p ^ b * n') = p ^ min a b * Nat.gcd m' n' := by sorry
