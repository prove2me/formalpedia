-- Prove2me | Theorems.hex_e8.hex_73.Thm_GlobalTheory_CompanionTheory_LeviGen_prX_ind_le
-- name    : GlobalTheory.CompanionTheory.LeviGen.prX_ind_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:01:30.067486+00:00
-- url     : https://prove2.me/theorems/e873fa96-2a97-5c9e-9a6a-6228715d4952
-- title:
--   Levi Gen: pr X ind le
-- statement:
--   The Levi Gen construction uses the pr X ind le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicHaarFiniteInfiniteProduct.lean#L83-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicHaarFiniteInfiniteProduct.lean#L83-L105

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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

theorem GlobalTheory.CompanionTheory.LeviGen.prX_ind_le {A : Type} [CommRing A] (s : A →+* A) {n r : ℕ} (J : Matrix (Fin n) (Fin n) A) (Z W : Matrix (Fin n) (Fin r) A)
    (k : Fin r) : prX s J Z W (ind {i | i ≤ k}) =
      Z.submatrix id (Fin.castLE k.2) * Formalism.UG.cT s (W.submatrix id (Fin.castLE k.2)) * J := by sorry
