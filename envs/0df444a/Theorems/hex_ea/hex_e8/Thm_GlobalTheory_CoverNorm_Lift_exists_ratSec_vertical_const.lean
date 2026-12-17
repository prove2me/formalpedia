-- Prove2me | Theorems.hex_ea.hex_e8.Thm_GlobalTheory_CoverNorm_Lift_exists_ratSec_vertical_const
-- name    : GlobalTheory.CoverNorm.Lift.exists_ratSec_vertical_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:22:51.769079+00:00
-- url     : https://prove2.me/theorems/eae84d27-5099-5693-8a1c-69e61280d34f
-- title:
--   Lift: exists rat Sec vertical const
-- statement:
--   The Lift construction uses the exists rat Sec vertical const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverNormsRationalSectionDivisor.lean#L30-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverNormsRationalSectionDivisor.lean#L30-L97

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_0f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOnPts
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Definitions.hex_be.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndex
import Definitions.hex_90.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverNormsRationalSectionDivisor
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_20.hex_1a.Thm_GlobalTheory_TwistTop_Refines_logNorm
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.Mean4O GlobalTheory.HermLB
open GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ShFam.Pad GlobalTheory.FlatSecCover
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxPts
open GlobalTheory GlobalTheory.CoverNorm GlobalTheory.CoverNorm.Lift

theorem GlobalTheory.CoverNorm.Lift.exists_ratSec_vertical_const : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (L : HermLB V.p) (φ : Y.Fn)
    (a : ∀ σ : F →+* ℂ, Pts Y σ → ℝ) (l : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ),
    GlobalTheory.CoverNorm.Norms V L (fun _ => φ) a l → (∀ σ, ∃ C : ℝ, ∀ y, a σ y = C) →
    letI : IsLocallyNoetherian V.X := V.ar.isLocallyNoetherian
    ∃ (r : L.B.ι → V.X.functionFieldˣ) (hr : IsRatSec L.B r),
      (∀ z, (L.div hr).mult z ≠ 0 → (V.p z).asIdeal ≠ ⊥) ∧
      ∀ σ, ∃ a : ℝ, ∀ y ∈ offSupp V.p σ (L.div hr), logNorm (L.φ σ) r y = a := by sorry
