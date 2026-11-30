-- Prove2me | Theorems.hex_ec.hex_75.Thm_GlobalTheory_FockCompare_WeylInduct_mem_of_killed
-- name    : GlobalTheory.FockCompare.WeylInduct.mem_of_killed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:23:44.956916+00:00
-- url     : https://prove2.me/theorems/ec75a414-13a9-5b3e-8024-ff3660613a2c
-- title:
--   Weyl Induct: mem of killed
-- statement:
--   The Weyl Induct construction uses the mem of killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemOfIsKilledByOperatorProductsVacuumCreation.lean#L97-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemOfIsKilledByOperatorProductsVacuumCreation.lean#L97-L117

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_22.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemOfIsKilledByOperatorProductsVacuumCreation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.WeylInduct
open GlobalTheory.FockCompare
variable {I M : Type} [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.FockCompare.WeylInduct.mem_of_killed : ∀ (I M : Type) [AddCommGroup M] [Module ℂ M] (a c : I → Module.End ℂ M) (n : ℕ) (e : Fin n → I) (lam : ℂ), lam ≠ 0 → (∀ i, a i * (∑ k, c (e k) * a (e k)) = ((∑ k, c (e k) * a (e k)) + lam • (1 : Module.End ℂ M)) * a i) → ∀ P : Submodule ℂ M, (∀ m, (∀ i, a i m = 0) → m ∈ P) → (∀ i, ∀ m ∈ P, c i m ∈ P) → ∀ (N : ℕ) (m : M), Killed a N m → m ∈ P := by sorry
