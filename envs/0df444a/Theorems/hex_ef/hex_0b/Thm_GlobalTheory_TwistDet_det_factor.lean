-- Prove2me | Theorems.hex_ef.hex_0b.Thm_GlobalTheory_TwistDet_det_factor
-- name    : GlobalTheory.TwistDet.det_factor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:18:50.167368+00:00
-- url     : https://prove2.me/theorems/ef0b48a8-ac11-42c1-9614-52f9679d43e6
-- title:
--   Twist Det: det factor
-- statement:
--   The Twist Det construction uses the det factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L142-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L142-L208

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : ℕ} {b : Bool} {n : ℕ}
variable {A : Module.End (X.O i) (Y.Fm i j b)} {bs : Fin n → Y.Fm i j b} {e : Fin n → Y.Dat i j b} {x : X.O i}
open Classical

theorem GlobalTheory.TwistDet.det_factor {ch : Set (PlE D.host)} {sg : Bool} (hrel : Rel Y i j b ch sg)
    {Ball : Submodule (X.O i) (Y.Fm i j b)} (hbs : LinearIndependent (X.O i) bs)
    (hAB : Ball.map A ≤ Submodule.span (X.O i) (Set.range bs)) {t : ℕ → PlE D.host → Matrix (Fin n) (Fin n) (X.O i)}
    (ht : ∀ m P, HkIdx i m P → ∀ a, hkO Y i j b m P (bs a) = ∑ c, t m P c a • bs c)
    (hAc : ∀ m P, HkIdx i m P → A ∘ₗ hkO Y i j b m P = hkO Y i j b m P ∘ₗ A) {M : ℕ}
    (hx : ∀ Q, (∀ P ∈ Q, IsSplitPl D.host P) → ClsQ (D := D) Q → Disjoint Q (X.S0 i) → ∀ a,
      Disjoint Q (Y.lev i j b (e a)) → x • Y.thU i j b Q M (e a) ∈ LinearMap.range (Ball.subtype.rTensor _))
    {ι : Type} [Fintype ι] {A₀ : Finset (PlE D.host)} {P : ι → PlE D.host}
    {d : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))} (hd : IsCoord Y i M d)
    (hA : SlopeTestRemainingChoices X i M A₀ P fun q => d (P q)) (hq : placesOver D.host.E D.host.q ⊆ A₀)
    (hd' : placesOver D.host.E D.host.d ⊆ A₀) (hlev : ∀ a, Y.lev i j b (e a) ⊆ A₀)
    {P' : ι → PlE D.host} (hP' : ∀ q, Over (P q) (P' q)) (hch : ∀ q, P' q ∈ ch) {σ : ι → GE N}
    (hσ : ∀ q, IsFrob (N.plOm.1 (P' q)) (normV (P' q)) (σ q)) {k : ℕ} {u : ι → (X.Ok i k)ˣ}
    (hu : ∀ q, u q ^ (X.l i ^ M) = 1) {J₀ : Finset ι} (hJ₀ : ∀ q, q ∉ J₀ → u q = 1) {Q₀ : Finset (PlE D.host)}
    (hQ₀ : IsSub P J₀ Q₀) {χ₀ : Multiplicative (DelQM D.host (X.l i) Q₀ M) →* (X.Ok i k)ˣ} (hχ₀ : IsChi P Q₀ u χ₀)
    {m₀ : Matrix (Fin n) (Fin n) (X.Ok i k)} (hm₀ : Coord A bs e x Q₀ M k χ₀ m₀) (J : Finset ι) :
    Disjoint J J₀ → ∀ (Q : Finset (PlE D.host)) (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ)
      (m : Matrix (Fin n) (Fin n) (X.Ok i k)), IsSub P (J ∪ J₀) Q → IsChi P Q u χ → Coord A bs e x Q M k χ m →
      m.det = (∏ q ∈ J, (polyMat D.R.r (fun m => hcoef i (P' q) m • t m (P' q)) (algebraMap _ (X.Ok i k))
        ((sgnProd sg u fun q' => Multiplicative.toAdd (d (P q') (σ q)) : (X.Ok i k)ˣ) : X.Ok i k)).det) * m₀.det := by sorry
