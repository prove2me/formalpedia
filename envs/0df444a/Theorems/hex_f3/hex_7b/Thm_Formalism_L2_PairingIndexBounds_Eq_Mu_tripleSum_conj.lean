-- Prove2me | Theorems.hex_f3.hex_7b.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_tripleSum_conj
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:28:24.354824+00:00
-- url     : https://prove2.me/theorems/f37ba106-ada1-57a2-a75d-c7af7cdea4b1
-- title:
--   Mu: triple Sum conj
-- statement:
--   The Mu construction uses the triple Sum conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L241-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L241-L276

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_conj (hT : TripleData H α Λ₁ Λ₂ Λ₃) (m m' r : V →+ V) (e : ℕ)
    (inv : ∀ x, m' (m x) = x + e • r x) (hm1 : ∀ x ∈ Λ₁, m x ∈ Λ₁) (hm'1 : ∀ x ∈ Λ₁, m' x ∈ Λ₁)
    (her2 : ∀ x ∈ Λ₂, e • r x ∈ Λ₁) (her3 : ∀ x ∈ Λ₃, e • r x ∈ Λ₁)
    (hmα1 : ∀ x ∈ Λ₁, α (m x) = α x) (hmα2 : ∀ x ∈ Λ₂, α (m x) = α x) (hmα3 : ∀ x ∈ Λ₃, α (m x) = α x)
    (hmH : ∀ z ∈ Λ₃, ∀ y ∈ Λ₂, ∃ k : ℤ, altE H (m z) (m y) = -altE H z y + 2 * k)
    {A₂ A₃ : Finset V} (hA₂ : ∀ x ∈ A₂, x ∈ Λ₂) (hA₃ : ∀ x ∈ A₃, x ∈ Λ₃)
    (hi₂ : Set.InjOn m ↑A₂) (hi₃ : Set.InjOn m ↑A₃) :
    tripleSum H α Λ₁ (A₂.image m) (A₃.image m) = conj (tripleSum H α Λ₁ A₂ A₃) := by sorry
