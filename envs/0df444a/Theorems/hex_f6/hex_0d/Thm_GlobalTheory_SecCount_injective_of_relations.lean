-- Prove2me | Theorems.hex_f6.hex_0d.Thm_GlobalTheory_SecCount_injective_of_relations
-- name    : GlobalTheory.SecCount.injective_of_relations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:47:32.347356+00:00
-- url     : https://prove2.me/theorems/f60de9c2-8b50-54c3-9982-8c4b077b9a87
-- title:
--   Sec Count: injective of relations
-- statement:
--   The Sec Count construction uses the injective of relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CountQAtStGenericSectionPrimes.lean#L28-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CountQAtStGenericSectionPrimes.lean#L28-L83

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SecCount
open MvPolynomial

theorem GlobalTheory.SecCount.injective_of_relations {K Γ L : Type} [Field K] [CommRing Γ] [IsDomain Γ] [Algebra K Γ] [Field L]
    [Algebra K L] {D N : ℕ} (hΓ : Algebra.trdeg K Γ ≤ D) (ψ : Γ →ₐ[K] L) (t : Fin D × Fin N → L)
    (ht : AlgebraicIndependent K t) (y : Fin N → Γ) (k₁ : Fin N) (hy : ψ (y k₁) = 1)
    (hrel : ∀ i, ∑ k, t (i, k) * ψ (y k) = 0) : Function.Injective ψ := by sorry
