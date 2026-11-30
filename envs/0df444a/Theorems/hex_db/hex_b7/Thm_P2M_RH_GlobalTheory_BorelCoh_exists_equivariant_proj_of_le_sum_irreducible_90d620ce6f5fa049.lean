-- Prove2me | Theorems.hex_db.hex_b7.Thm_P2M_RH_GlobalTheory_BorelCoh_exists_equivariant_proj_of_le_sum_irreducible_90d620ce6f5fa049
-- name    : P2M_RH_GlobalTheory_BorelCoh_exists_equivariant_proj_of_le_sum_irreducible_90d620ce6f5fa049
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:56:11.801236+00:00
-- url     : https://prove2.me/theorems/dbb7262a-3eab-53d1-95db-02d7f3cd3492
-- title:
--   P2 M RH Global Theory Borel Coh exists equivariant proj of le sum irreducible 90d620ce6f5fa049: P2 M RH Global Theory Borel Coh exists equivariant proj of le sum irreducible 90d620ce6f5fa049
-- statement:
--   The P2 M RH Global Theory Borel Coh exists equivariant proj of le sum irreducible 90d620ce6f5fa049 construction uses the P2 M RH Global Theory Borel Coh exists equivariant proj of le sum irreducible 90d620ce6f5fa049 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsEquivariantProjOfLeSumIrreducible.lean#L7-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsEquivariantProjOfLeSumIrreducible.lean#L7-L66

import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsEquivariantProjOfLeSumIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BorelCoh CategoryTheory
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.BorelCoh

theorem P2M_RH_GlobalTheory_BorelCoh_exists_equivariant_proj_of_le_sum_irreducible_90d620ce6f5fa049 {M O : Type} [AddCommGroup M] [Module ℂ M]
    (act : O → Module.End ℂ M) (V : Submodule ℂ M) (hVst : ∀ o, ∀ x ∈ V, act o x ∈ V)
    (hV : V ≤ ⨆ (W : Submodule ℂ M) (_ : (∀ o, ∀ x ∈ W, act o x ∈ W) ∧ W ≠ ⊥ ∧
      ∀ W' ≤ W, (∀ o, ∀ x ∈ W', act o x ∈ W') → W' = ⊥ ∨ W' = W), W) :
    ∃ p : M →ₗ[ℂ] M, (∀ o, ∀ x ∈ (⨆ (W : Submodule ℂ M) (_ : (∀ o, ∀ x ∈ W, act o x ∈ W) ∧ W ≠ ⊥ ∧
      ∀ W' ≤ W, (∀ o, ∀ x ∈ W', act o x ∈ W') → W' = ⊥ ∨ W' = W), W), p (act o x) = act o (p x)) ∧
      (∀ x, p x ∈ V) ∧ (∀ x ∈ V, p x = x) := by sorry

alias «GlobalTheory».«BorelCoh».«exists_equivariant_proj_of_le_sum_irreducible» := P2M_RH_GlobalTheory_BorelCoh_exists_equivariant_proj_of_le_sum_irreducible_90d620ce6f5fa049
