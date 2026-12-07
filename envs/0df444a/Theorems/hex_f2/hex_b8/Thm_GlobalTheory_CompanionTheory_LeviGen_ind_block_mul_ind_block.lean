-- Prove2me | Theorems.hex_f2.hex_b8.Thm_GlobalTheory_CompanionTheory_LeviGen_ind_block_mul_ind_block
-- name    : GlobalTheory.CompanionTheory.LeviGen.ind_block_mul_ind_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:01:30.041823+00:00
-- url     : https://prove2.me/theorems/f2b86b4c-7d3d-594d-9d93-3f20b11687b4
-- title:
--   Levi Gen: ind block mul ind block
-- statement:
--   The Levi Gen construction uses the ind block mul ind block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicHaarFiniteInfiniteProduct.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicHaarFiniteInfiniteProduct.lean#L69-L81

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart

theorem GlobalTheory.CompanionTheory.LeviGen.ind_block_mul_ind_block {A : Type} [CommRing A] {r : ℕ} (T : Finset (Fin r)) {k l : Fin r} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) :
    (ind (block T k) : Fin r → A) * ind (block T l) = 0 := by sorry
