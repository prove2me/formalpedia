-- Prove2me | Theorems.hex_fa.hex_42.Thm_GlobalTheory_HeightCounting_SerCopy_exists_preTie
-- name    : GlobalTheory.HeightCounting.SerCopy.exists_preTie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:02:06.739922+00:00
-- url     : https://prove2.me/theorems/fa429ec7-89ee-562f-bdc0-ec9694ed0abf
-- title:
--   Ser Copy: exists pre Tie
-- statement:
--   The Ser Copy construction uses the exists pre Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNewThetaDataSeriesClassSumsLattices.lean#L39-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNewThetaDataSeriesClassSumsLattices.lean#L39-L77

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_2d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideTw
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KeepSideBMtVPlaces
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideBTies
import Definitions.hex_7e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsOfFi
import Definitions.hex_59.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSetupPinnedCh
import Definitions.hex_d6.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadingRealSide
import Definitions.hex_07.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTieWithSeries
import Definitions.hex_51.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentRowsMap
import Definitions.hex_6a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MtLatFgOfReps
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondStepHeckeOperatorsNormalisedSumsStatement
import Definitions.hex_33.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteHomEqOfFramesKeepMatricesStatement
import Definitions.hex_f1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNewThetaDataSeriesClassSumsLattices
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2c.hex_f6.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_sg0
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK HkIdx)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerCopy

theorem GlobalTheory.HeightCounting.SerCopy.exists_preTie : GlobalTheory.Published.GlobalArtinReciprocity → ∀ (D : D7) (Γ : Type) [Group Γ] [Fintype Γ] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd) (kKs : Ks →+* ↥D.LL0) (hk : ∀ x : Ks, ((kKs x : ↥D.LL0) : D.what₂.LL) = algebraMap Ks D.what₂.LL x) (Rw : RowSide D) (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) hL eig θ (Bs : SideB D R.C Rw (lowAll D) Pq (ratDatR R cG kKs hk) hL eig θ) (Sb : Finset (PlE D.host)) (v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW j σ).Vec) (hF : D.host.F = maximalRealSubfield D.host.E), GlobalTheory.Mem.R3.Pins R F cG → GlobalTheory.Mem.R3.Holds R F → (∀ j, FWT.IsChosenExtremalVector R.toRealDat j (sg0 D A3.A) (v₀ j _)) → (∀ j : Fin D.R.m, (R.FW j).IsKsForm) → GlobalTheory.HeightCounting.SerCopy.HkAd R Sb hL → (∀ i, Sb ⊆ D.ntw.S0 i) → TauTrue Bs.exp → CharSide D R.C → ValLL0 D R.C → (∀ v, v ∈ placesOver D.host.E D.host.pde ∨ v ∈ placesOver D.host.E D.host.pde' → IsSplitPl D.host v) → (∀ v, NG.OverPl (Pq v) v) → IsChoice (D := D) (Set.range Pq) → (∀ t, ∀ P ∈ R.Q t, P ∈ Set.range Pq) → (∃ Z : GlobalTheory.LamTie.LamDat D, Z.Ok) → (∀ j, FWT.VStd D j) → Nonempty (GlobalTheory.HeightCounting.SerCopy.PreTie (GlobalTheory.HeightCounting.SerCopy.ysOf Bs) v₀ Bs.exp hF Pq) := by sorry
