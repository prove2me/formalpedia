-- Prove2me | Theorems.hex_f7.hex_6c.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_rule_diag
-- name    : PositivityTheory.ThKG.Loc.Cone.Vf.rule_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:13.220769+00:00
-- url     : https://prove2.me/theorems/f76cbfa7-c9fb-5d7c-bb27-c575c9f12387
-- title:
--   Vf: rule diag
-- statement:
--   The Vf construction uses the rule diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/StarMemSchA.lean#L273-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/StarMemSchA.lean#L273-L289

import Definitions.hex_23.hex_5f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_MemIntLocOfIdem
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_5d.hex_cd.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_StarMemSchA
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Vf
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {v : Pl F}

theorem PositivityTheory.ThKG.Loc.Cone.Vf.rule_diag {ψ : AddChar (AF F) ℂ} {JX : Matrix (Fin n) (Fin n) (AE F E)} {JW : Matrix (Fin d) (Fin d) (AE F E)}
    {κ : Type} [Fintype κ] {d' : Darboux (symp (R := AF F) (cA σ) (-1) JW JX) κ}
    {dd : Darboux (symp (R := AF F) (cA σ) (-1) JW (dbl JX)) (κ ⊕ κ)} (hdd : IsDblCoord (cA σ) (-1) JW JX d' dd)
    {χ : Chr F E} {omd} (hr : SiegelRule (cA σ) (adeleClass F) ψ (-1) JW (dbl JX) dd χ (diagCols (Fin n)) omd)
    (p : UG (cA σ) (dbl JX)) (t : GL (Fin n) (AE F E))
    (hp : p.1.1 * (diagCols (Fin n) : Matrix _ _ (AE F E)) = (diagCols (Fin n) : Matrix _ _ (AE F E)) * t.1)
    (ht : χ (Matrix.GeneralLinearGroup.det t) = 1) {Φ : (κ → AF F) → ℂ} (h : Φ ∈ schA F κ) (h0 : Φ ≠ 0) {c : ℂ}
    (hc : omd p (boxFun Φ (star Φ)) = c • boxFun Φ (star Φ)) :
    c = ((((adeleClass F).modu (Units.map (Algebra.norm (AF F) : AE F E →* AF F) (Matrix.GeneralLinearGroup.det t)) : ℝ) ^
      ((d : ℝ) / 2) : ℝ) : ℂ) := by sorry
