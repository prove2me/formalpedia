-- Prove2me | Theorems.hex_f7.hex_89.Thm_GlobalTheory_ClassSumSpanCore_kernel_eq_shortVal
-- name    : GlobalTheory.ClassSumSpanCore.kernel_eq_shortVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:22:53.917526+00:00
-- url     : https://prove2.me/theorems/f789fdd7-87bb-5b72-9582-bf62d87032b4
-- title:
--   Class Sum Span Core: kernel eq short Val
-- statement:
--   The Class Sum Span Core construction uses the kernel eq short Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumsSpanCuspFormsBaseTupleSecondField.lean#L169-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumsSpanCuspFormsBaseTupleSecondField.lean#L169-L264

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpan
import Definitions.hex_77.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionSecond
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_a1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsAtRecordCore
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LettersEqFockVarsCore
import Definitions.hex_07.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCoreStatement
import Definitions.hex_89.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormClassSumNormalisedData
import Definitions.hex_32.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuplesStatement
import Definitions.hex_c7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoefficientMapExtremalEqPhaseSmulLettersStatement
import Definitions.hex_36.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelOneClassEqClassicalShortSeriesStatement
import Definitions.hex_40.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelFinitePointMemSpanRationalFormLiftsStatement
import Definitions.hex_0a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpanCuspFormsBaseTupleSecondField
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_35.hex_12.Thm_GlobalTheory_AdTh_SerOne_kernel_eq_shortVal
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ClassSumSpanCore
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
open GlobalTheory.ClassScalarValue GlobalTheory.PtId
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {F : Face D A}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
  {i : Fin D.R.m} {Tp : Type} {tup : Tp → T0}
set_option maxHeartbeats 2000000

theorem GlobalTheory.ClassSumSpanCore.kernel_eq_shortVal (hC : GlobalTheory.Hk3.Core R F) (hT : TieIn T R κ v₀) (O : OMDat T.toCore R i Unit (fun _ => A.μ0))
    (hP : O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0)) {ka : ℂ} (hka : IoAt O (v₀ i (sg0 D A)) ka)
    {δ : ℤˣ} (hδ : ClsAt R i (iotaW T i) δ) {cst : (T.U ((i : ℕ) + 1) O.s0).Comp → ℂ}
    (hcc : CcIs R.θ (Vc D i) (Wc D i) (rank_Wc i) (T.U ((i : ℕ) + 1) O.s0) O.dict O.mu (T.x₀ ((i : ℕ) + 1) O.s0)
      (R.ωP i A.μ0) (R.vacP i) cst)
    (φ : (Fin (Vc D i).rank → LevQc (T.Q.Dw ((i : ℕ) + 1)) T.Q.l) → O.c'.F)
    (hφ : PhiIs R i (inC O.c') A.μ0 (iotaW T i) (Mfr T.Q.l • ⊤) φ) [StarRing (𝓞 D.host.E)]
    (nab : NabV (T.Q.Xo ((i : ℕ) + 1)) O.c') (hnab : IsNab (T.Q.Xo ((i : ℕ) + 1)) O.c' nab)
    (h : GA D (Vc D i)) (La : GenLat D.host.E (Vc D i).rank) (N : ℕ) (hsp : SplitOffBad (Vc D i) (O.bad ()) h)
    (hla : ∀ v, v ∈ La.La ↔ (fun j => star (v j)) ∈ Bridge.hLat (Vc D i) (fin (Vc D i) h)) (hN : La.LevOK N T.Q.l.M)
    (hg : GlobalTheory.ClassScalarCompare.Guard T.Q.H (O.bad ()) (Bridge.hLat (Vc D i) (fin (Vc D i) h)))
    (w : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ) (hw : ∀ ρ, (w ρ : (R.MW i (sg0 D A)).sm ρ) = v₀ i (sg0 D A) ρ)
    (xs : VsV D i O.c'.F) (g' : GA D (Wc D i)) (hx : (O.dict g').2 ∈ ((unfO O).X (O.dict g').1).dom) (t : ℂ)
    (ht : letI : Algebra O.c'.F ℂ := (inC O.c').toAlgebra
      ShortValAt (T.Q.Xo ((i : ℕ) + 1)) O.c' nab (phiHat O.c' φ) La 1 N (O.io xs)
        (unC (Formalism.L2.PjFree.Unf.ofPj (unfO O)) (O.dict g').1 ⟨(O.dict g').2, hx⟩) t) :
    thetaKO (R.ωP i A.μ0) h g' (R.ptP i A.μ0 (R.ioP i (PiTensorProduct.tprod ℂ w) (O.c0' xs))) =
      cmpConst D ka δ (degW (T.Q.Dw ((i : ℕ) + 1)) (wtA (κ i))) * cst (O.dict g').1 * O.mu g' *
        inC O.c' (O.epF () (Bridge.hLat (Vc D i) (fin (Vc D i) h))) * t := by sorry
