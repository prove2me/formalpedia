-- Prove2me | Theorems.hex_de.hex_b5.Thm_GlobalTheory_SerAll_ser_of_exact
-- name    : GlobalTheory.SerAll.ser_of_exact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:26:42.760248+00:00
-- url     : https://prove2.me/theorems/deb57aa2-67b5-59fe-97a3-a21720d28b47
-- title:
--   Ser All: ser of exact
-- statement:
--   The Ser All construction uses the ser of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneMapEveryNormalisedFamilyAtCoreConstants.lean#L71-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneMapEveryNormalisedFamilyAtCoreConstants.lean#L71-L138

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCore
import Definitions.hex_89.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormClassSumNormalisedData
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoefficientMapExtremalEqPhaseSmulLetters
import Definitions.hex_ad.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelOneClassEqClassicalShortSeries
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaOneMapBaseTupleOfCharacterisationExtremal
import Definitions.hex_0a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpanCuspFormsBaseTupleSecondField
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelOfLinearMap
import Definitions.hex_a4.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneMapEveryNormalisedFamilyAtCoreConstants
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_87.hex_a9.Thm_GlobalTheory_Phase_IsMu_ph
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.SerAll
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
  Formalism.L2.DIV GlobalTheory.FieldBC Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.MainNotions Formalism.IndefR.Links Formalism.IndefR.Mult GlobalTheory.OneMapAll
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {C : Core D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat D A C.Q.c.F} {i : Fin D.R.m} {Tp : Type} {tup : Tp → T0}
set_option maxHeartbeats 1000000

theorem GlobalTheory.SerAll.ser_of_exact (hL : LawsM C) (O : OMDat C R i Unit (fun _ => A.μ0)) (M : OMDat C R i Tp tup) (hle : O.c'.F ≤ M.c'.F)
    (hlev : M.lev = O.lev) {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} (hn : κ.n = (Vc D i).rank) {v₀ ι x₀ x₁} (hO : O.Pins κ v₀ ι x₀)
    (hM : M.Pins κ v₀ ι x₁) (hspan : ClassSumsSpan O κ) (cE cF : ∀ s : C.Q.c.F →+* ℂ, (C.U ((i : ℕ) + 1) s).Comp → ℂ)
    {ph S a b : ℂ} (hrow : O.OneMapOf κ v₀ (cE O.s0) ph) (ha : ∃ m : ℕ, 0 < m ∧ a ^ m = 1) (hb : ∃ m : ℕ, 0 < m ∧ b ^ m = 1)
    (eO : ExactAt O κ v₀ (cF O.s0) S a) (eM : ExactAt M κ v₀ (cF M.s0) S b)
    (hrule : ∀ t x, ∃ f ∈ cuspOver M κ, IsSum M t x f) :
    ∃ (ζ : ℂ) (z : G), (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) ∧ z ∈ Subgroup.center G ∧
      ∀ (t : Tp) (h : M.Cl' t → GA D (Vc D i)) (J' : Subgroup (Bridge.Gf (Vc D i))),
      RepsR R i (tup t) h (M.bad t) J' (M.Lh t) (M.gam t) (M.vol t) →
      ∀ (y : (R.HV i (tup t)).H) (x : M.Cl' t → VsV D i M.c'.F), Place R i (tup t) h M.c0' y x →
      ∀ f ∈ sec (C.Q.Xo ((i : ℕ) + 1)) M.c' (wtA κ) (Vc D i).rank, IsSum M t x f → ∀ g : GA D (Wc D i),
        ph * R.thF i (tup t) y v₀ g = ζ * cE M.s0 (M.dict g).1 * (lieFac (C.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA κ) : ℂ) * M.mu g *
          rdU (unfBC M.hle (C.U ((i : ℕ) + 1)) (inC M.c')) (actLev M.c' M.lev2 z f) (M.dict g).1 (M.dict g).2 := by sorry
