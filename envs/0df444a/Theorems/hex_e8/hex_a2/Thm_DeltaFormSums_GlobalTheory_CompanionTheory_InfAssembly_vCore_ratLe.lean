-- Prove2me | Theorems.hex_e8.hex_a2.Thm_DeltaFormSums_GlobalTheory_CompanionTheory_InfAssembly_vCore_ratLe
-- name    : DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly.vCore_ratLe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:41:40.965487+00:00
-- url     : https://prove2.me/theorems/e8a264ec-4182-588a-bf6b-230adeadc87d
-- title:
--   Inf Assembly: v Core rat Le
-- statement:
--   The Inf Assembly construction uses the v Core rat Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSumSizeBoundLargeDataFromFactors.lean#L470-L511
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSumSizeBoundLargeDataFromFactors.lean#L470-L511

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryConjSplitSupportedFiniteAdelicPoi
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_20.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSq
import Definitions.hex_84.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSumSizeBoundLargeDataFromFactors
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DeltaFormSums
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
noncomputable section
open DeltaFormSums.GlobalTheory DeltaFormSums.GlobalTheory.CompanionTheory DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R)

theorem DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly.vCore_ratLe {σ : D.what₂.LL →+* ℂ} {Φ : ch.G.Datum} (hOK : ch.S.SumOK A.μ0 Φ) (hD : DepthAt ch)
    (Ψ : FinPt ch.G (.top 0) → VV ℂ (wt ch.G (.top 0))) (Fo : FinPt ch.G (.grid 0 D.R.m) → VV ℂ (listedWt ch.G (.grid 0 D.R.m)))
    {nB nC nD rT rP : ℝ} (hrT : 0 ≤ rT) (hrP : 0 ≤ rP) (hnC : 0 ≤ nC) (hnD : 0 ≤ nD)
    (hB : ((ch.S.supp A.μ0 Φ).ncard : ℝ) ≤ nB)
    (hC : ∀ β ∈ ch.S.supp A.μ0 Φ, (Nat.card (ch.S.Classes A.μ0 Φ β) : ℝ) ≤ nC)
    (hN : ∀ β ∈ ch.S.supp A.μ0 Φ, ∀ τ, IsCosetExpansion ch.S.toGridChoice A.μ0 Φ β (expDepth ch.S.toGridChoice A.μ0 Φ β) τ →
      (τ.support.card : ℝ) ≤ nD)
    (hT : ∀ β ∈ ch.S.supp A.μ0 Φ, ∀ x y, RatLe σ ((∏ v, ((ch.S.term A.μ0 Φ β v).coef : ℂ)) *
      ∏ v, (ch.S.term A.μ0 Φ β v).datum (ch.S.colAt A.μ0 v x) (ch.S.rowAt A.μ0 v y)) rT)
    (hP : ∀ β, ∀ d, Occurs ch.S.toGridChoice A.μ0 Φ β d → ∀ c : ch.S.Classes A.μ0 Φ β,
      RatLe σ (lastPair ch.G (ch.S.colMap d (ch.S.ptTop c) (Ψ (ch.S.ptTop c 0))) (ch.S.rowMap d (ch.S.ptRow c) (Fo (ch.S.ptRow c 0)))) rP) :
    RatLe σ (ch.S.vCore A.μ0 Φ Ψ Fo) (nB * (nC * (nD * (rT * rP)))) := by sorry
