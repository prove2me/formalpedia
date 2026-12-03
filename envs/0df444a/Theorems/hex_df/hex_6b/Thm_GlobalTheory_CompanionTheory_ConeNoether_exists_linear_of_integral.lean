-- Prove2me | Theorems.hex_df.hex_6b.Thm_GlobalTheory_CompanionTheory_ConeNoether_exists_linear_of_integral
-- name    : GlobalTheory.CompanionTheory.ConeNoether.exists_linear_of_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:46.688723+00:00
-- url     : https://prove2.me/theorems/df6bea28-5b0b-5dc3-b725-76ebd4eb0c67
-- title:
--   Cone Noether: exists linear of integral
-- statement:
--   The Cone Noether construction uses the exists linear of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L118-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L118-L216

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailMore
import Definitions.hex_56.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeNoether

theorem GlobalTheory.CompanionTheory.ConeNoether.exists_linear_of_integral {K σ : Type} [Field K] [Infinite K]
    (I : Ideal (MvPolynomial σ K)) (hI : ∀ f ∈ I, ∀ n : ℕ, homogeneousComponent n f ∈ I)
    (hne : I ≠ ⊤) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] (l : ι → MvPolynomial σ K), Fintype.card ι = n →
      (∀ i, (l i).IsHomogeneous 1) →
      (∀ s : MvPolynomial σ K ⧸ I,
        IsIntegral (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (l i))) s) →
      ∃ (m : ℕ) (y : Fin m → MvPolynomial σ K), (∀ i, (y i).IsHomogeneous 1) ∧
        AlgebraicIndependent K (fun i => Ideal.Quotient.mk I (y i)) ∧
        ∀ s : MvPolynomial σ K ⧸ I,
          IsIntegral (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (y i))) s := by sorry
