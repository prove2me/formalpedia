-- Prove2me | Theorems.hex_e8.hex_30.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_PrimDec_mem_primV_of
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypMass.PrimDec.mem_primV_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:58:44.37655+00:00
-- url     : https://prove2.me/theorems/e8302d71-a118-5588-b9b7-802d04c75503
-- title:
--   Prim Dec: mem prim V of
-- statement:
--   The Prim Dec construction uses the mem prim V of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorsContentDecomposition.lean#L100-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorsContentDecomposition.lean#L100-L190

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_99.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyMeasurableSetPrimV
import Definitions.hex_29.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeGramScalarAlmostAll
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_ca.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicPairUnitaryTransitiveStatement
import Definitions.hex_72.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitQuadraticOrderPrincipalStatement
import Definitions.hex_8f.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticOrderPrincipalStatement
import Definitions.hex_0a.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderQuadraticAlmostAllStatement
import Definitions.hex_88.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveVectorsContentDecomposition
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypMass GlobalTheory.CompanionTheory.WeilSiegel.HypMass.PrimDec
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M d : ℕ}
  (J : Matrix (Fin M) (Fin M) E) (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypMass.PrimDec.mem_primV_of (O : Subring (Fv F v ⊗[F] E))
    (hO : ∀ y, y ∈ O ↔ ∀ k, (Algebra.TensorProduct.basis (Fv F v) b).repr y k ∈ v.adicCompletionIntegers F)
    (hstab : ∀ y ∈ O, sigR (Fv F v) σ y ∈ O) (hss : ∀ z, sigR (Fv F v) σ (sigR (Fv F v) σ z) = z)
    (h2 : IsUnit (2 : O))
    (hgood : ∀ s β : O, IsUnit β → sigR (Fv F v) σ β = β → ∃ ε z : O,
      (ε : Fv F v ⊗[F] E) * sigR (Fv F v) σ ε = 1 ∧ ((β : Fv F v ⊗[F] E) - sigR (Fv F v) σ ε * s) * z = 1)
    (Hi : Matrix (Fin (M + 2)) (Fin (M + 2)) (Fv F v ⊗[F] E))
    (hHO : ∀ i j, JR (Fv F v) (hypOne J) i j ∈ O) (hHiO : ∀ i j, Hi i j ∈ O)
    (hmul : JR (Fv F v) (hypOne J) * Hi = 1)
    (hJ : ∀ i j, sigR (Fv F v) σ (JR (Fv F v) (hypOne J) j i) = JR (Fv F v) (hypOne J) i j)
    (y : Fin 1 → Fin (M + 2) → Fv F v ⊗[F] E) (hy : ∀ i, y 0 i ∈ O)
    (a : Fin (M + 2) → Fv F v ⊗[F] E) (ha : ∀ i, a i ∈ O) (hsum : ∑ k, a k * y 0 k = 1)
    (hiso : hform (sigR (Fv F v) σ) (JR (Fv F v) (hypOne J)) (y 0) (y 0) = 0) : y ∈ primV σ J b v := by sorry
