-- Prove2me | Theorems.hex_e3.hex_cb.Thm_GlobalTheory_exists_injective_full_comap_map_eq
-- name    : GlobalTheory.exists_injective_full_comap_map_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:33:42.472625+00:00
-- url     : https://prove2.me/theorems/e3cbc087-1723-5c8e-8eed-fb974bac4468
-- title:
--   Global Theory: exists injective full comap map eq
-- statement:
--   The Global Theory construction uses the exists injective full comap map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitelyGeneratedLatticeFullEmbedding.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitelyGeneratedLatticeFullEmbedding.lean#L8-L31

import Mathlib
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitelyGeneratedLatticeFullEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open GlobalTheory

theorem GlobalTheory.exists_injective_full_comap_map_eq : ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (W : Submodule (𝓞 K) (Fin m → K)), W.FG → ∃ α : (Fin (latRank K W) → K) →ₗ[K] (Fin m → K), Function.Injective α ∧ Full (W.comap (α.restrictScalars (𝓞 K))) ∧ (W.comap (α.restrictScalars (𝓞 K))).map (α.restrictScalars (𝓞 K)) = W := by sorry
