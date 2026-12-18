-- Prove2me | Theorems.hex_e8.hex_ec.Thm_GlobalTheory_HalfGeo_halfData_flag
-- name    : GlobalTheory.HalfGeo.halfData_flag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:11:24.486414+00:00
-- url     : https://prove2.me/theorems/e8ec5f32-8a55-5c4c-a199-157d23ec1f59
-- title:
--   Half Geo: half Data flag
-- statement:
--   The Half Geo construction uses the half Data flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfDataAdelicMetricPrime.lean#L281-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfDataAdelicMetricPrime.lean#L281-L343

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplitStatement
import Definitions.hex_13.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointTorsionSplitStatement
import Definitions.hex_c2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExistsStatement
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocallyStatement
import Definitions.hex_b4.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjectiveStatement
import Definitions.hex_41.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivStdSymp
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_00.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixResultStatement
import Definitions.hex_ad.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismResultStatement
import Definitions.hex_43.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionResultStatement
import Definitions.hex_69.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpectralResultStatement
import Definitions.hex_25.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterOfSpectralResultStatement
import Definitions.hex_55.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsResultStatement
import Definitions.hex_55.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingResultStatement
import Definitions.hex_49.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityResultStatement
import Definitions.hex_b7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineDegreeStatement
import Definitions.hex_e7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearityResultStatement
import Definitions.hex_01.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyResultOfHodgeTateKernelStatement
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullResultStatement
import Definitions.hex_6a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointResultOfFullStatement
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvergenceResultStatement
import Definitions.hex_7c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartResultStatement
import Definitions.hex_96.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestResultOfPointStatement
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleResultStatement
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfDataAdelicMetricPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)} {F : Type} [Field F] [NumberField F] {ε : F ≃+* c.F}
  (C : GlobalTheory.ShFam.FlagCpt Z ε)

theorem GlobalTheory.HalfGeo.halfData_flag (hGram : GramSt) (hHom : HomSt) (hExt : ExtSt) (hSpec : SpecSt) (hChar : CharSt) (hGens : GensSt)
    (hLift : LiftSt) (hPt : PointSt) (hIso : IsoSt) (hChart : ChartSt) (hTest : TestSt) (hConv : ConvSt) (hBun : BundleSt)
    [IsLocallyNoetherian Z.X] (hX : Z.X.IsSeparated) (M₀ : GlobalTheory.TrueGeo.Model C.Y) (ρ₀ : M₀.X ⟶ Z.X)
    (hM : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M₀.X) (hρ : M₀.j ≫ ρ₀ = C.π ≫ GlobalTheory.Toroidal.genι Z)
    (hpq : 1 ≤ Dw.p + Dw.q) {g : ℕ} (hg : (letters Dw).length = g) (hrk : g + g = Module.finrank ℤ Dw.La)
    {Cx : CxSt F} (hm : Mets C Cx) (a : ℕ → Bool) (ha : {q | a q = true}.Finite) (R : Option ℝ) (p : ℕ) [hp : Fact p.Prime]
    (hap : a p = true) :
    HalfDataC (fun k : Fin g => adlOf C hm (wholeSym a R (Sum.inl k : Fin g ⊕ Fin g))) p := by sorry
