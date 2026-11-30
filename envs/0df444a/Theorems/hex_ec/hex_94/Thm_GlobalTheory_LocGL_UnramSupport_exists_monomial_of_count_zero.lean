-- Prove2me | Theorems.hex_ec.hex_94.Thm_GlobalTheory_LocGL_UnramSupport_exists_monomial_of_count_zero
-- name    : GlobalTheory.LocGL.UnramSupport.exists_monomial_of_count_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:10:50.512821+00:00
-- url     : https://prove2.me/theorems/ec94c40d-1c9e-52cd-991f-c0da1f74d555
-- title:
--   Unram Support: exists monomial of count zero
-- statement:
--   The Unram Support construction uses the exists monomial of count zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialOfCountZero.lean#L23-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialOfCountZero.lean#L23-L138

import Mathlib
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthFilterFinRange
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_cc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShuffleCountLinearIndependentClasses
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_c6.hex_24.Thm_GlobalTheory_SmGL_Exponents_Realised_monomial
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.UnramSupport
open MvPolynomial ValuativeRel

theorem GlobalTheory.LocGL.UnramSupport.exists_monomial_of_count_zero (I S : Type 1) (A : Type) [DecidableEq A] [LinearOrder A]
    (Ψ : (I →₀ ℤ) ≃+ MvPolynomial S ℤ) (M : I → List A → ℕ∞) (U : Set S) (ℓ : S → List A)
    (φ : S → GlobalTheory.ShuffleAlgebra ℚ A) (hinj : Set.InjOn ℓ U)
    (hU : ∀ Δ ∈ U, GlobalTheory.IsLyndon (ℓ Δ) ∧ φ Δ = GlobalTheory.ShuffleAlgebra.word ℚ (ℓ Δ))
    (h0 : ∀ Δ ∉ U, φ Δ = 0)
    (H : ∀ m : S →₀ ℕ, 0 ≤ Ψ.symm (MvPolynomial.monomial m 1) ∧ ∃ s : Multiset (List A),
      (∀ w, ((Ψ.symm (MvPolynomial.monomial m 1)).sum fun x a => (a.toNat : ℕ∞) * M x w) =
        (s.count w : ℕ∞)) ∧ (s.map (GlobalTheory.ShuffleAlgebra.word ℚ)).sum = m.prod fun Δ e => φ Δ ^ e)
    (y : I) (hy : ∀ w, M y w = 0) :
    ∃ m : S →₀ ℕ, (∃ Δ ∈ m.support, Δ ∉ U) ∧ Ψ.symm (MvPolynomial.monomial m 1) y ≠ 0 := by sorry
