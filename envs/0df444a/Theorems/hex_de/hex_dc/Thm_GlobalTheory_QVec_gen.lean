-- Prove2me | Theorems.hex_de.hex_dc.Thm_GlobalTheory_QVec_gen
-- name    : GlobalTheory.QVec.gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:20:04.16996+00:00
-- url     : https://prove2.me/theorems/dedcb0aa-fa90-5fab-8157-81dda93f1c00
-- title:
--   QVec: gen
-- statement:
--   The QVec construction uses the gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuadraticExtensionCharactersPlaces.lean#L189-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuadraticExtensionCharactersPlaces.lean#L189-L237

import Mathlib
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RescOne
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentSubMulComplementEqComplement
import Definitions.hex_ae.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixSupportedAtPlaceOfIsHalfSplitPoint
import Definitions.hex_e9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationTwoVariableModelAndLineExte
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_a6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationEqOnVacuaOfEqOneStatement
import Definitions.hex_72.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionIntegralAdelicReductionStatement
import Definitions.hex_1f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceFrameMovedBackIsLatticeBasisStatement
import Definitions.hex_85.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralFrameMatrixIffMemSplitHalfHomLatticeStatement
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ListConvolutionDistinctPlacesSupportedAndComposiStatement
import Definitions.hex_d5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseEqOfSameIdempotentPrimeStatement
import Definitions.hex_11.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuadraticExtensionCharactersPlaces
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_b5.hex_08.Thm_Formalism_G0_TopsWeightFunctionBounds_comb
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_01.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_gen
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_21.hex_13.Thm_Formalism_L2_SG_Pf_RedConj0Pf_comb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.AdForm ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QVec
open GlobalTheory.LocMod.StepVec
open Formalism.L2.DIV (kP resS)
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.QVec.gen {r : ℕ} {k : Fin r → Type} [∀ i, Field (k i)] [∀ i, ValuativeRel (k i)] [∀ i, TopologicalSpace (k i)] [∀ i, IsNonarchimedeanLocalField (k i)] (q : ∀ i, GlobalTheory.FinPl.SplitPt D (k i))
    (pl : Fin r → Formalism.L2.DIV.Pl D.host.E) (hq : ∀ i, Formalism.L2.NTheta.IsIdemAt (q i).e (pl i)) (hU : ∀ i, (q i).UnitAA)
    (hv : Function.Injective fun i => (q i).v) {Q : Finset (Formalism.L2.DIV.Pl D.host.E)} (hQ : ∀ PP, PP ∈ Q ↔ ∃ i, pl i = PP)
    {P : GlobalTheory.FinPl.Pl D → Prop} (hP : ∀ p, P p ↔ ∃ i, (q i).v = p) {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {χS χT}
    {om : Om S T} (hom : IsWeilDatumO ψ S T χS χT om) {ΛS : GlobalTheory.FinPl.Lat S} {ΛT : GlobalTheory.FinPl.Lat T} (hS : IsSelfDualC S ΛS)
    (hT : IsSelfDualC T ΛT) {βS : GL (Fin S.rank) (EAf D)} {βT : GL (Fin T.rank) (EAf D)} (g : GA D S) (h : GA D T)
    {L : Formalism.L2.DIV.LevDat D.host.E ℂ S.rank} (hL : L.Pg = ∅) {sS sT χj ξ vac} {d : WO S T →₀ ℂ} (h0 : vac ≠ 0)
    (hd : GlobalTheory.FinPl.CombAt P d)
    (hst : IsStepVecOf ψ θ S T sS sT (ΛS : Set _) (ΛT : Set _) βS βT L χj Q ξ vac (comb ψ S T d vac))
    (c : Fin r → WO S T →₀ ℂ) (hc : ∀ i, ∀ u ∈ (c i).support, IsHalf ((q i).e + cA D (q i).e) u)
    (hlat : ∀ i (π' : EAf D →+* k i), (∀ a, π' (toEAf D a) = (q i).pr a) →
      (∀ y : Fin S.rank → k i, (∀ a, y a ∈ 𝒪[k i]) ↔
        (fun a => (q i).sec ((βS.val.map π' *ᵥ y) a)) ∈ GlobalTheory.FinPl.latV S ΛS (· = (q i).v)) ∧
      ∀ y : Fin T.rank → k i, (∀ a, y a ∈ 𝒪[k i]) ↔
        (fun a => (q i).sec ((βT.val.map π' *ᵥ y) a)) ∈ GlobalTheory.FinPl.latV T ΛT (· = (q i).v))
    (hput : ∀ e, IsIdemSum e Q → ∀ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) e (latO S T ΛS ΛT fun _ => True) 1 vac Tm →
      ∀ i, Puts ψ (om (g, h) ∘ₗ Tm) e βS βT Q (pl i) (locQ L.r (ξ (pl i))) (c i))
    (f : WO S T → ℂ) (hf : GlobalTheory.FinPl.Vac ψ S T ΛS ΛT P f) :
    om (g, h) (comb ψ S T d f) = comb ψ S T (aconv (List.ofFn c)) (om (g, h) f) := by sorry
