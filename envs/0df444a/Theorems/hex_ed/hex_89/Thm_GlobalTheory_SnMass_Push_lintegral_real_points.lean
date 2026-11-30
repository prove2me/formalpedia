-- Prove2me | Theorems.hex_ed.hex_89.Thm_GlobalTheory_SnMass_Push_lintegral_real_points
-- name    : GlobalTheory.SnMass.Push.lintegral_real_points
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:59:50.122162+00:00
-- url     : https://prove2.me/theorems/ed899a28-0232-546e-b108-00771dbfb775
-- title:
--   Push: lintegral real points
-- statement:
--   The Push construction uses the lintegral real points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralFintypeProd.lean#L91-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralFintypeProd.lean#L91-L133

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Push

theorem GlobalTheory.SnMass.Push.lintegral_real_points : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μw : InfinitePlace E → Measure (Mt k r)) (θ : InfinitePlace E → (Ainf F ⊗[F] E →+* ℂ)) (α : Measure (HA (Ainf F) σ J)), IsCMExt F E σ → IsHermND σ J → IsModelAt J A → (∀ w, SigmaFinite (μw w)) → (∀ w, Formalism.MainNotions.StandardLattice.IsInfEmb w.embedding (θ w)) → (∀ B : InfinitePlace E → Set (Mt k r), (∀ w, MeasurableSet (B w)) → MeasurableSet {h : HA (Ainf F) σ J | ∀ w, ∃ b ∈ B w, Matrix.of b * A w = A w * (((HA.mat (Ainf F) σ J h : GL (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E)) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E))).map (θ w)} → α {h | ∀ w, ∃ b ∈ B w, Matrix.of b * A w = A w * (((HA.mat (Ainf F) σ J h : GL (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E)) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E))).map (θ w)} = ∏ w, μw w (B w)) → (∀ w, IsUnit (A w).det) ∧ ∀ Ψ : InfinitePlace E → Mt k r → ℝ≥0∞, (∀ w, Measurable (Ψ w)) → Measurable (fun h : HA (Ainf F) σ J => ∏ w, Ψ w (Matrix.of.symm (A w * (((HA.mat (Ainf F) σ J h : GL (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E)) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E))).map (θ w) * (A w)⁻¹))) ∧ ∫⁻ h, ∏ w, Ψ w (Matrix.of.symm (A w * (((HA.mat (Ainf F) σ J h : GL (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E)) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E))).map (θ w) * (A w)⁻¹)) ∂α = ∏ w, ∫⁻ g, Ψ w g ∂(μw w) := by sorry
