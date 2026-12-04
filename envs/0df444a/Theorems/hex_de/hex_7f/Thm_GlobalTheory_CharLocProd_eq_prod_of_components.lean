-- Prove2me | Theorems.hex_de.hex_7f.Thm_GlobalTheory_CharLocProd_eq_prod_of_components
-- name    : GlobalTheory.CharLocProd.eq_prod_of_components
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:27:08.020772+00:00
-- url     : https://prove2.me/theorems/de7f3b1f-4ed1-5907-ab22-05971d749afd
-- title:
--   Char Loc Prod: eq prod of components
-- statement:
--   The Char Loc Prod construction uses the eq prod of components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeCharEqProdLocalComponentsApproximating.lean#L27-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeCharEqProdLocalComponentsApproximating.lean#L27-L114

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CharLocProd

theorem GlobalTheory.CharLocProd.eq_prod_of_components {E : Type} [Field E] [NumberField E] {R A B : Type} [CommRing R] [CommRing A]
    [CommRing B] (p : R →+* A) (q : R →+* B) (inc : E →+* R)
    (ev : ∀ P : HeightOneSpectrum (𝓞 E), B →+* P.adicCompletion E)
    (hinc : ∀ P a, ev P (q (inc a)) = algebraMap E _ a)
    (I : AddSubgroup B) (hint : ∀ y, y ∈ I ↔ ∀ P, Valued.v (ev P y) ≤ 1)
    (e : HeightOneSpectrum (𝓞 E) → R) (hinf : ∀ P, p (e P) = 0) (h1 : ∀ P, ev P (q (e P)) = 1)
    (h0 : ∀ P P', P' ≠ P → ev P' (q (e P)) = 0) (c : Rˣ →* Circle) (N : ℕ) (hN : 0 < N)
    (hker : ∀ x : Rˣ, (p x = 1 ∧ q x ∈ I ∧ q (x⁻¹ : Rˣ) ∈ I) → (∃ y ∈ I, q x - 1 = N • y) → c x = 1)
    (x : Rˣ) (hx : p x = 1) (S : Finset (HeightOneSpectrum (𝓞 E))) (k : HeightOneSpectrum (𝓞 E) → Eˣ)
    (l : HeightOneSpectrum (𝓞 E) → Rˣ) (hl : ∀ P, (l P : R) = 1 + e P * (inc (k P) - 1))
    (hS : ∀ P ∈ S, Valued.v (ev P (q x)) = P.valuation E (k P : E) ∧
      Valued.v (ev P (q x) - algebraMap E _ (k P : E)) ≤ P.valuation E (N : E) * P.valuation E (k P : E))
    (hS' : ∀ P, P ∉ S → Valued.v (ev P (q x)) = 1 ∧ (N : 𝓞 E) ∉ P.asIdeal) :
    c x = ∏ P ∈ S, c (l P) := by sorry
