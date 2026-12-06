-- Prove2me | Theorems.hex_f3.hex_79.Thm_GlobalTheory_ColNorms_block
-- name    : GlobalTheory.ColNorms.block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:48:40.264439+00:00
-- url     : https://prove2.me/theorems/f379f049-0505-5045-8e6c-8b25bd04d06f
-- title:
--   Col Norms: block
-- statement:
--   The Col Norms construction uses the block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetCConstMul.lean#L83-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetCConstMul.lean#L83-L235

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_f5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMapCoeffSpaceOfJetStepPartitionTriplesStatement
import Definitions.hex_c5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSqStatement
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAtZeroReindexEqTaylorCoefficientStatement
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFinsetLinearCombinationStatement
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicNumbersExtensionConjVacuumNormSqStatement
import Definitions.hex_c8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTorsionTranslateCombinationEntireGaussianGroStatement
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationClosedUnderBoundedCombinationStatement
import Definitions.hex_25.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDualStatement
import Definitions.hex_8e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslatesStatement
import Definitions.hex_ba.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSemilocalHomLatticeClassesModStatement
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatSumThIndRegroupStatement
import Definitions.hex_cb.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuumStatement
import Definitions.hex_9e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGramPosSemidefAndNormAtPlaceStatement
import Definitions.hex_8c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetCConstMul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ColNorms

theorem GlobalTheory.ColNorms.block : GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.BlockBound → ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (dl : ℂ) (B : Base D cc dl) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (t0 : ℂ), X.Ok → s.Ok → StandardLatticesGL3.Crv D cc dl → GL3Theta.IsTwoTorsionPointUnkilled D (TaylorLogMetric.lamOf D cc dl) t0 → (∀ τ, cD τ ≠ 0) → ∀ (a b : ℕ), a < b → Even (a * b) → StandardLatticesGL3.ThetaVectorUpToUnits D (TaylorLogMetric.tor0 D cc dl) t0 (StandardLatticesGL3.stdL D a) (StandardLatticesGL3.stdL D b) (B.thZero a b) → ∀ (lam nu : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b), (∀ τ, GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.StepWeights (lam τ) (nu τ) (lam' τ)) → ∀ (S SB : Finset (HeightOneSpectrum (𝓞 X.E))) (cA c c' : ℕ), 0 < cA → 0 < c → 0 < c' → (ambOf s B χ cD).IndAdd a b S (cA * (c * c')) → JetsInField (ambOf s B χ cD) a b S (cA * (c * c')) (fun τ => ∑ i, (nu τ).w i) → ∀ (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K) (L : Submodule (𝓞 X.E) (Sp X.E a)) (fr : Frs X.E a SB) (L' : Submodule (𝓞 X.E) (Sp X.E b)) (fr' : Frs X.E b SB), IsSdLat L → IsSdLat L' → ∀ (Ξ : HomE X.E a b → X.K) (β : ℝ), SmallDatum S L L' c Ξ β → ∀ (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] (hK : ∀ k, s.σ₀ k ∈ M) (ρ : M →ₐ[ℚ] ℂ), TaylorLogMetric.DataIn D B.tor M → (∀ τ, cD τ ∈ M) → TaylorLogMetric.CoefIn D (B.thZero a b) M → ‖((ρ : M →+* ℂ).comp (s.σ₀.codRestrict M hK)) (muInvDet sel SB mU mI L fr * (muInvDet sel SB mU mI L' fr')⁻¹)‖ ≤ 1 → CoefOpLe ((ρ : M →+* ℂ).comp (s.σ₀.codRestrict M hK)) lam lam' (kerOf (thDistC (ambOf s B χ cD) S SB (cA * (c * c')) sel mU mI lam lam' fun τ => GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.lastEntry (nu τ)) S cA (c * c') L fr L' fr' Ξ) (GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.tmax b nu (β * (c : ℝ) ^ (2 * (Module.finrank ℚ X.E * a * b)) * Real.sqrt (supConst D a b) * Real.exp (logThAt B M ρ a b / 2)) fun τ => Real.exp (logOmAt B cD M ρ (s.iT τ))) := by sorry
