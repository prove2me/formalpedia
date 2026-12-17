-- Prove2me | Theorems.hex_fb.hex_fb.Thm_GlobalTheory_ZRep_central_reps
-- name    : GlobalTheory.ZRep.central_reps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:19:49.136725+00:00
-- url     : https://prove2.me/theorems/fbfb19ac-8a00-5247-b9d2-15c93abf8d13
-- title:
--   ZRep: central reps
-- statement:
--   The ZRep construction uses the central reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusActionIntegrality.lean#L102-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusActionIntegrality.lean#L102-L432

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_c5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVecExistsUnique
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBound
import Definitions.hex_f4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjointFrameMatrixIntegralOfConjugateHalf
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatrixReductionEqOfHalfIdempotentSubset
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualHalfLatticeDetectingCharacter
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_19.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserFamilyHostFieldIntegersStatement
import Definitions.hex_e5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralScalarInverseUniformisersIdempotentSumStatement
import Definitions.hex_ab.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletedLatticeHalfIffFrameMatrixIntegralStatement
import Definitions.hex_94.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumIntegralDivUniformisersIffReductionStatement
import Definitions.hex_61.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralLiftResiduesIdempotentSumStatement
import Definitions.hex_af.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateHalfPrescribedAdjointFrameMatrixStatement
import Definitions.hex_41.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletedLatticeConjugateHalfIffDualStatement
import Definitions.hex_1b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeHalfRepresentativesModReductionsStatement
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusActionIntegrality
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_IsLogBounded_diagonal
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory.ZRep

theorem GlobalTheory.ZRep.central_reps : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0
    : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra
    Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → QGuard R → ∀ (i
    : Fin D.R.m) (t : T0), (∃ eQ : AE D, IsIdemSum eQ (R.Q
    t)) ∧ (∃ ϖ : Pl D.host.E → 𝓞 D.host.E, ∀ PP : Pl D.host.E, ϖ PP ∈ PP.asIdeal ∧ ϖ PP ∉ PP.asIdeal ^ 2) ∧ ∀ (eQ
    : AE D) (es : Pl D.host.E → AE D) (ϖ : Pl D.host.E → 𝓞 D.host.E), IsIdemSum eQ (R.Q
    t) → (∀ PP ∈ R.Q t, Formalism.L2.NTheta.IsIdemAt (es
    PP) PP) → (∀ PP ∈ R.Q t, ϖ PP ∈ PP.asIdeal ∧ ϖ PP ∉ PP.asIdeal ^ 2) → eQ = ∑ PP ∈ R.Q t, es PP → (∃ z : GA D (Vc
    D i), mt (Vc D i) z = Matrix.diagonal fun _ => (1 + ∑ PP ∈ R.Q t, (es PP * (incA D ((ϖ PP
    : D.host.E)⁻¹) - 1) + cA D (es PP) * (incA D (star (ϖ PP : D.host.E)) - 1)))) ∧ ∀ z : GA D (Vc D
    i), (mt (Vc D i) z = Matrix.diagonal fun _ => (1 + ∑ PP ∈ R.Q t, (es PP * (incA D ((ϖ PP
    : D.host.E)⁻¹) - 1) + cA D (es PP) * (incA D (star (ϖ PP : D.host.E)) -
    1)))) → ∀ Λ : AddSubgroup (WO (Vc D i) (Wc D i)), Λ = latO (Vc D i) (Wc D i) (R.ΛV i) (R.ΛW
    i) (fun _ => True) → (IsCentAt i (R.Q t) z ∧ SuppAt eQ (Vc D i) z ∧ (∃ x : (AE D)ˣ, IsDetAt (cA
    D eQ) (Vc D i) z x ∧ (x : AE D) = 1 + ∑ PP ∈ R.Q t, cA D (es PP) * (incA D (star (ϖ PP
    : D.host.E)) ^ (Vc D i).rank - 1)) ∧ (∀ w : WO (Vc D i) (Wc D i), IsHalf eQ w → actO (Vc D
    i) (Wc D i) z 1 w = (∑ PP ∈ R.Q t, es PP * incA D (ϖ PP : D.host.E)) • w ∧ actO (Vc D i) (Wc D
    i) z⁻¹ 1 w = (∑ PP ∈ R.Q t, es PP * incA D ((ϖ PP : D.host.E)⁻¹)) • w) ∧ (∀ w : WO (Vc D i) (Wc
    D i), IsHalf (cA D eQ) w → actO (Vc D i) (Wc D i) z 1 w = cA D (∑ PP ∈ R.Q t, es PP * incA D ((ϖ
    PP : D.host.E)⁻¹)) • w ∧ actO (Vc D i) (Wc D i) z⁻¹ 1 w = cA D (∑ PP ∈ R.Q t, es PP * incA D (ϖ
    PP : D.host.E)) • w)) ∧ ∃ (Λe Λc : AddSubgroup (WO (Vc D i) (Wc D i))) (Xe Xc Re Rc : Finset (WO
    (Vc D i) (Wc D i))), Rc = Xc.image (actO (Vc D i) (Wc D i) z 1) ∧ Re = Xe.image (actO (Vc D i)
    (Wc D i) z⁻¹ 1) ∧ ((∀ w, w ∈ Λe ↔ IsHalf eQ w ∧ actO (Vc D i) (Wc D i) z⁻¹ 1 w ∈ Λ) ∧
    (∀ u ∈ Λ, u.map (fun y => eQ * y) ∈ Λ) ∧ Λe ≤ Λ ∧ (∀ w ∈ Λ, IsHalf eQ w → actO (Vc D i) (Wc D
    i) z 1 w ∈ Λ) ∧ (∀ u, IsHalf (cA D eQ) u → (u ∈ Λ ↔ ∀ l ∈ Λ, IsHalf eQ l → R.ψ (symplO (Vc D i)
    (Wc D i) l u) = 1)) ∧ (∀ u, IsHalf (cA D eQ) u → ((∀ l ∈ Λe, IsHalf eQ l → R.ψ (symplO (Vc D i)
    (Wc D i) l u) = 1) ↔ actO (Vc D i) (Wc D i) z⁻¹ 1 u ∈ Λ)) ∧
    (∀ d ∈ Λ, IsHalf eQ d → d ∉ Λe → ∃ u, IsHalf (cA D eQ) u ∧ (∀ l ∈ Λe, IsHalf eQ l → R.ψ (symplO
    (Vc D i) (Wc D i) l u) = 1) ∧ R.ψ (symplO (Vc D i) (Wc D i) d u) ≠ 1) ∧
    (∀ x ∈ Xe, x ∈ Λ ∧ IsHalf eQ x) ∧ (∀ w ∈ Λ, IsHalf eQ w → ∃! x, x ∈ Xe ∧ w - x ∈ Λe) ∧
    (∀ u ∈ Rc, IsHalf (cA D eQ) u ∧ ∀ l ∈ Λe, IsHalf eQ l → R.ψ (symplO (Vc D i) (Wc D i) l u) = 1)
    ∧ (∀ u, IsHalf (cA D eQ) u → (∀ l ∈ Λe, IsHalf eQ l → R.ψ (symplO (Vc D i) (Wc D i) l
    u) = 1) → ∃! v, v ∈ Rc ∧ u - v ∈ Λ) ∧ (∀ u ∈ Rc, actO (Vc D i) (Wc D i) z⁻¹ 1 u ∈ Λ ∧ IsHalf (cA
    D eQ) u) ∧ (∀ w, actO (Vc D i) (Wc D i) z⁻¹ 1 w ∈ Λ → IsHalf (cA D
    eQ) w → ∃! v, v ∈ Rc ∧ w - v ∈ Λ) ∧ Xe.card = (∏ PP ∈ R.Q t, Nat.card (kP PP)) ^ ((Vc D i).rank
    * (Wc D i).rank) ∧ Rc.card = (∏ PP ∈ R.Q t, Nat.card (kP PP)) ^ ((Vc D i).rank * (Wc D i).rank)
    ∧ (∀ w, IsHalf eQ w → (w ∈ Λ ↔ IsIntM (frMapO (Vc D i) (Wc D i) (R.βV i) (R.βW i) w))) ∧
    (∀ w ∈ Λ, ∀ w' ∈ Λ, IsHalf eQ w → IsHalf eQ w' → (w - w' ∈ Λe ↔ ∀ PP ∈ R.Q t, redM PP (frMapO
    (Vc D i) (Wc D i) (R.βV i) (R.βW i) w) = redM PP (frMapO (Vc D i) (Wc D i) (R.βV i) (R.βW i)
    w'))) ∧ (∀ Y : ∀ PP : Pl D.host.E, Matrix (Fin (Wc D i).rank) (Fin (Vc D i).rank) (kP
    PP), ∃! x, x ∈ Xe ∧ ∀ PP ∈ R.Q t, redM PP (frMapO (Vc D i) (Wc D i) (R.βV i) (R.βW i)
    x) = Y PP)) ∧ ((∀ w, w ∈ Λc ↔ IsHalf (cA D eQ) w ∧ actO (Vc D i) (Wc D i) z 1 w ∈ Λ) ∧
    (∀ u ∈ Λ, u.map (fun y => (cA D eQ) * y) ∈ Λ) ∧ Λc ≤ Λ ∧ (∀ w ∈ Λ, IsHalf (cA D eQ) w → actO (Vc
    D i) (Wc D i) z⁻¹ 1 w ∈ Λ) ∧ (∀ u, IsHalf (cA D (cA D eQ)) u → (u ∈ Λ ↔ ∀ l ∈ Λ, IsHalf (cA D
    eQ) l → R.ψ (symplO (Vc D i) (Wc D i) l u) = 1)) ∧ (∀ u, IsHalf (cA D (cA D
    eQ)) u → ((∀ l ∈ Λc, IsHalf (cA D eQ) l → R.ψ (symplO (Vc D i) (Wc D i) l u) = 1) ↔ actO (Vc D
    i) (Wc D i) z 1 u ∈ Λ)) ∧ (∀ d ∈ Λ, IsHalf (cA D eQ) d → d ∉ Λc → ∃ u, IsHalf (cA D (cA D
    eQ)) u ∧ (∀ l ∈ Λc, IsHalf (cA D eQ) l → R.ψ (symplO (Vc D i) (Wc D i) l u) = 1) ∧ R.ψ (symplO
    (Vc D i) (Wc D i) d u) ≠ 1) ∧ (∀ x ∈ Xc, x ∈ Λ ∧ IsHalf (cA D eQ) x) ∧ (∀ w ∈ Λ, IsHalf (cA D
    eQ) w → ∃! x, x ∈ Xc ∧ w - x ∈ Λc) ∧ (∀ u ∈ Re, IsHalf (cA D (cA D eQ)) u ∧ ∀ l ∈ Λc, IsHalf (cA
    D eQ) l → R.ψ (symplO (Vc D i) (Wc D i) l u) = 1) ∧ (∀ u, IsHalf (cA D (cA D
    eQ)) u → (∀ l ∈ Λc, IsHalf (cA D eQ) l → R.ψ (symplO (Vc D i) (Wc D i) l
    u) = 1) → ∃! v, v ∈ Re ∧ u - v ∈ Λ) ∧ (∀ u ∈ Re, actO (Vc D i) (Wc D i) z 1 u ∈ Λ ∧ IsHalf (cA D
    (cA D eQ)) u) ∧ (∀ w, actO (Vc D i) (Wc D i) z 1 w ∈ Λ → IsHalf (cA D (cA D
    eQ)) w → ∃! v, v ∈ Re ∧ w - v ∈ Λ) ∧ Xc.card = (∏ PP ∈ R.Q t, Nat.card (kP PP)) ^ ((Vc D i).rank
    * (Wc D i).rank) ∧ Re.card = (∏ PP ∈ R.Q t, Nat.card (kP PP)) ^ ((Vc D i).rank * (Wc D i).rank)
    ∧ (∀ w, IsHalf (cA D eQ) w → (w ∈ Λ ↔ IsIntM (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) w)))
    ∧ (∀ w ∈ Λ, ∀ w' ∈ Λ, IsHalf (cA D eQ) w → IsHalf (cA D eQ) w' → (w - w' ∈ Λc ↔
    ∀ PP ∈ R.Q t, redM PP (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) w) = redM PP (frMapAdj (Vc D
    i) (Wc D i) (R.βV i) (R.βW i) w'))) ∧ (∀ Y : ∀ PP : Pl D.host.E, Matrix (Fin (Vc D i).rank) (Fin
    (Wc D i).rank) (kP PP), ∃! x, x ∈ Xc ∧ ∀ PP ∈ R.Q t, redM PP (frMapAdj (Vc D i) (Wc D i) (R.βV
    i) (R.βW i) x) = Y PP)) := by sorry
