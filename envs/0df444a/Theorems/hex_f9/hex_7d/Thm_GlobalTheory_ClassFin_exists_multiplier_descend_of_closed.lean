-- Prove2me | Theorems.hex_f9.hex_7d.Thm_GlobalTheory_ClassFin_exists_multiplier_descend_of_closed
-- name    : GlobalTheory.ClassFin.exists_multiplier_descend_of_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:05:40.455245+00:00
-- url     : https://prove2.me/theorems/f97dc3b9-d2e9-5bc3-aca1-4b88115fbf6e
-- title:
--   Class Fin: exists multiplier descend of closed
-- statement:
--   The Class Fin construction uses the exists multiplier descend of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMultiplierDescendBlockDiagPartOfRatIdempot.lean#L10-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMultiplierDescendBlockDiagPartOfRatIdempot.lean#L10-L62

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNilpotentTmulSubTmulOfConstOnFibresStatement
import Definitions.hex_18.hex_57.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCommonDenominatorNilpotentCoboundaryStatement
import Definitions.hex_80.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsMultiplierDescendBlockDiagPartOfRatIdempot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.exists_multiplier_descend_of_closed {σ X : Type} [Fintype σ] [Nonempty X] (p : X → σ → ℂ)
    (hcl : ∀ y : σ → ℂ, (∀ f : MvPolynomial σ ℂ, (∀ x, MvPolynomial.aeval (p x) f = 0) →
      MvPolynomial.aeval y f = 0) → ∃ x, p x = y)
    (q : σ → MvPolynomial σ ℂ) (s : Finset (MvPolynomial σ ℂ))
    (hs : ∀ f ∈ s, ∀ x x', (∀ i, MvPolynomial.aeval (p x) (q i) = MvPolynomial.aeval (p x') (q i)) →
      MvPolynomial.aeval (p x) f = MvPolynomial.aeval (p x') f) :
    ∃ b : MvPolynomial σ ℂ, (∃ x, MvPolynomial.aeval (p x) (MvPolynomial.aeval q b) ≠ 0) ∧
      ∀ f ∈ s, ∃ b' : MvPolynomial σ ℂ, ∀ x,
        MvPolynomial.aeval (p x) (MvPolynomial.aeval q b) * MvPolynomial.aeval (p x) f =
          MvPolynomial.aeval (p x) (MvPolynomial.aeval q b') := by sorry
