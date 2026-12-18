-- Prove2me | Theorems.hex_e3.hex_a2.Thm_GlobalTheory_HtAdd_ht_comb
-- name    : GlobalTheory.HtAdd.ht_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:47:03.66319+00:00
-- url     : https://prove2.me/theorems/e3a2321e-8bec-5e25-8915-09d657f254c1
-- title:
--   Ht Add: ht comb
-- statement:
--   The Ht Add construction uses the ht comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightAdditiveInSymbols.lean#L63-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightAdditiveInSymbols.lean#L63-L126

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_eb.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqnRatio
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightOfInducedBundle
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_c3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetsOfParOf
import Definitions.hex_72.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaRationalFunctionStatement
import Definitions.hex_51.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightSupportFiniteStatement
import Definitions.hex_94.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquationRatioUnitLocalStatement
import Definitions.hex_a8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricNormDivisorSumStatement
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAdditiveInSymbols
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CategoryTheory AlgebraicGeometry IsDedekindDomain GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtAdd
open Classical

theorem GlobalTheory.HtAdd.ht_comb {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {ι : Type} (s : Finset ι) (n : ι → ℤ)
    (Bw : Adl C Y) (B : ι → Adl C Y) (hnw : Bw.n = 1) (hn : ∀ i, (B i).n = 1) {x : Y.X}
    (hx : IsClosed ({x} : Set Y.X)) (g : Y.Fn)
    (hcx : ∀ σ (z : Pts Y σ), under z = x →
      Real.log (C.pn Y σ Bw.D (Bw.m σ) (C.cx Y σ ((eqn Bw.D x)⁻¹ : Y.Fnˣ)) z) / 2 -
          (Bw.n : ℕ) * Bw.ci (InfinitePlace.mk σ) =
        ∑ i ∈ s, (n i : ℝ) * (Real.log (C.pn Y σ (B i).D ((B i).m σ) (C.cx Y σ ((eqn (B i).D x)⁻¹ : Y.Fnˣ)) z) / 2 -
          ((B i).n : ℕ) * (B i).ci (InfinitePlace.mk σ)) + Real.log ‖ratVal g z‖)
    (hlg : ∀ v (ε : Ext v) (y : AlgPt Y), below y.1 = x →
      Bw.lg v ε y = ∑ i ∈ s, (n i : ℝ) * (B i).lg v ε y + Real.log (ε.w (valAt y.1 g)))
    (hS : ∀ i ∈ s, (Function.support fun v : HeightOneSpectrum (𝓞 F) => if h : Nonempty (Ext v) then
        ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x), (B i).lg v h.some y else 0).Finite)
    (hg : (Function.support fun v : HeightOneSpectrum (𝓞 F) => if h : Nonempty (Ext v) then
        ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x), Real.log (h.some.w (valAt y.1 g)) else 0).Finite)
    (hpf : (∑ σ : F →+* ℂ, ∑ᶠ (z : Pts Y σ) (_ : under z = x), Real.log ‖ratVal g z‖) +
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (if h : Nonempty (Ext v) then
        ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x), Real.log (h.some.w (valAt y.1 g)) else 0) = 0) :
    Bw.ht x = ∑ i ∈ s, (n i : ℝ) * (B i).ht x := by sorry
