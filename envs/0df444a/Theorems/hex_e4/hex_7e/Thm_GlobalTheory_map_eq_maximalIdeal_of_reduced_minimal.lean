-- Prove2me | Theorems.hex_e4.hex_7e.Thm_GlobalTheory_map_eq_maximalIdeal_of_reduced_minimal
-- name    : GlobalTheory.map_eq_maximalIdeal_of_reduced_minimal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:33:25.181166+00:00
-- url     : https://prove2.me/theorems/e47e8833-fa54-5a5c-96dc-092c49b60b88
-- title:
--   Global Theory: map eq maximal Ideal of reduced minimal
-- statement:
--   The Global Theory construction uses the map eq maximal Ideal of reduced minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReducedIdealMapMaximal.lean#L60-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReducedIdealMapMaximal.lean#L60-L77

import Mathlib
import Definitions.hex_0b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedIdealMapMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.map_eq_maximalIdeal_of_reduced_minimal :
    ∀ {B R : Type} [CommRing B] [CommRing R] (ψ : B →+* R),
    ψ.Finite → ψ.FormallyUnramified → ∀ (Q : Ideal R) [Q.IsPrime] (J : Ideal B), J ≤ Q.comap ψ →
    IsReduced (B ⧸ J) → (∀ P : Ideal B, P.IsPrime → J ≤ P → P ≤ Q.comap ψ → P = Q.comap ψ) →
    J.map ((algebraMap R (Localization.AtPrime Q)).comp ψ) = maximalIdeal (Localization.AtPrime Q) := by sorry
