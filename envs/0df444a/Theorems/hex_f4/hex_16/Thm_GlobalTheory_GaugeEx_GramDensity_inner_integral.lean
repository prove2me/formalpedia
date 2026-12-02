-- Prove2me | Theorems.hex_f4.hex_16.Thm_GlobalTheory_GaugeEx_GramDensity_inner_integral
-- name    : GlobalTheory.GaugeEx.GramDensity.inner_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:28:08.391027+00:00
-- url     : https://prove2.me/theorems/f4167eb3-70f1-57e8-a0f8-6c0a43f97eb9
-- title:
--   Gram Density: inner integral
-- statement:
--   The Gram Density construction uses the inner integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramMapPairsContinuousDensityNearDiagonal.lean#L201-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramMapPairsContinuousDensityNearDiagonal.lean#L201-L265

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_94.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LrActScalar
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetConsColNeZero
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
import Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompacts
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_4a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramDensity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]

theorem GlobalTheory.GaugeEx.GramDensity.inner_integral (hσ : IsCMExt F E σ) (hR : Nice R) {M : ℕ}
    {J : Matrix (Fin (M + 1)) (Fin (M + 1)) E} {x : Fin 1 → Fin (M + 1) → E} {a : F}
    {B : Matrix (Fin (M + 1)) (Fin M) E} {J' : Matrix (Fin M) (Fin M) E} (hst : StepData σ J x a B J')
    {lam : Measure (R ⊗[F] E)} {ν : Measure R} (hl : lam.IsAddHaarMeasure) (hν : ν.IsAddHaarMeasure)
    {γ : R} (hγ : IsUnit γ) {m' : Measure (Fin 1 → Fin M → (R ⊗[F] E))}
    (hm' : FibAt R σ J' (tupMeas lam 1 M) ν γ m') (hgc : Continuous (gram3 R σ J))
    {n : (R ⊗[F] E) → R}
    (hn : ∀ (g : HA R σ J) (y : Fin 1 → Fin (M + 1) → (R ⊗[F] E)) (y' : Fin 1 → Fin M → (R ⊗[F] E)) (r r' : R) (t : (R ⊗[F] E)),
      g • ratTup (F := F) R x = y →
      gram3 R σ J ![algebraMap R (R ⊗[F] E) r • y 0, t • y 0 + algebraMap R (R ⊗[F] E) r' • pairOf R σ J B y g y' 1] =
        (r * r * algebraMap F R a, algebraMap R (R ⊗[F] E) (r * algebraMap F R a) * t, n t + r' * r' * qR R σ J' (y' 0)))
    {W : Set R} {ρ : R → R} (hW : MeasurableSet W) (hρ : ∀ b ∈ W, IsUnit (ρ b) ∧ ρ b * ρ b * γ = b)
    (φ : (Fin 2 → Fin (M + 1) → (R ⊗[F] E)) → ℝ≥0∞) (hφ : Measurable φ)
    {S : Set (R × (R ⊗[F] E) × R)} (hS : MeasurableSet S) (r b : R) (hb : r * r * algebraMap F R a = b) (u : (R ⊗[F] E))
    (hu : algebraMap R (R ⊗[F] E) (r * algebraMap F R a) * u = 1) (hSW : ∀ t d, (b, t, d) ∈ S → d - n (u * t) ∈ W)
    (g : HA R σ J) (y : Fin 1 → Fin (M + 1) → (R ⊗[F] E)) (hy : g • ratTup (F := F) R x = y) :
    ∫⁻ z, (gram3 R σ J ⁻¹' S).indicator φ ![algebraMap R (R ⊗[F] E) r • y 0, z] ∂(Measure.pi fun _ => lam) =
      (modu (R ⊗[F] E) (inclR R (consCol x B).det) : ℝ≥0∞) * ((modu (R ⊗[F] E) u : ℝ≥0∞) *
      ∫⁻ t, ∫⁻ d, ∫⁻ y', S.indicator 1 (b, t, d) * (wt F E R M (ρ (d - n (u * t))) : ℝ≥0∞) *
        φ (psi (algebraMap R (R ⊗[F] E) r) (u * t) (algebraMap R (R ⊗[F] E) (ρ (d - n (u * t)))) (pairOf R σ J B y g y')) ∂m' ∂ν ∂lam) := by sorry
