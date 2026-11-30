-- Prove2me | Theorems.hex_df.hex_32.Thm_GroundTheory_Automorphic_exists_int_smul_mem_of_ratForm
-- name    : GroundTheory.Automorphic.exists_int_smul_mem_of_ratForm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:15.653127+00:00
-- url     : https://prove2.me/theorems/df325cdd-78c7-51e5-8637-4589c09ce63d
-- title:
--   Automorphic: exists int smul mem of rat Form
-- statement:
--   The Automorphic construction uses the exists int smul mem of rat Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L107-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L107-L121

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)

theorem GroundTheory.Automorphic.exists_int_smul_mem_of_ratForm
    (hM : IsUnit (traceGram H b).det) {θ : K} (hθ0 : θ ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ (g : unitaryPoints K E H (FinAdele K)) (v : ι → K ⊗[K] E),
      (∀ x ∈ adelicLattice b H g, ∃ n : ℤ, ratForm H θ v x = n) →
        (m : K) • v ∈ adelicLattice b H g := by sorry
