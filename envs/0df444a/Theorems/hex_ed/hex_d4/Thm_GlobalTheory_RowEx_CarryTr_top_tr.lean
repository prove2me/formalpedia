-- Prove2me | Theorems.hex_ed.hex_d4.Thm_GlobalTheory_RowEx_CarryTr_top_tr
-- name    : GlobalTheory.RowEx.CarryTr.top_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:50:20.26454+00:00
-- url     : https://prove2.me/theorems/edd4337e-c83b-57f1-8851-269bae171f4c
-- title:
--   Carry Tr: top tr
-- statement:
--   The Carry Tr construction uses the top tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CarrySecond.lean#L75-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CarrySecond.lean#L75-L91

import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_61.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CarrySecond
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
noncomputable section
open GlobalTheory GlobalTheory.RowEx GlobalTheory.RowEx.CarryTr
open GlobalTheory.Mem
open Matrix

theorem GlobalTheory.RowEx.CarryTr.top_tr {D : D7} {A A' B B' : HSp D} (eA : A' = A) (eB : B' = B) {ι : A.V →ₗ[D.host.E] B.V}
    {ι' : A'.V →ₗ[D.host.E] B'.V} (hι : HEq ι' ι) {a : Matrix (Fin B.rank) (Fin 1) D.host.E}
    {a' : Matrix (Fin B'.rank) (Fin 1) D.host.E} (ha : HEq a' a) (r : A.rank + 1 = B.rank) (r' : A'.rank + 1 = B'.rank)
    {fA : GL (Fin A.rank) D.host.E} {fA' : GL (Fin A'.rank) D.host.E} (hfA : HEq fA' fA)
    {fB : GL (Fin B.rank) D.host.E} {fB' : GL (Fin B'.rank) D.host.E} (hfB : HEq fB' fB)
    {uA : GfC A} {uA' : GfC A'} (huA : HEq uA' uA) {uB : GfC B} {uB' : GfC B'} (huB : HEq uB' uB)
    (h1 : ∀ i (k : Fin A.rank), fB.1 i (Formalism.L2.Col.Br.iC r.symm k) = (frameMat _ _ ι * fA.1) i k)
    (h2 : ∀ i, fB.1 i (Formalism.L2.Col.Br.iL r.symm) = a i 0)
    (h3 : HMul.hMul (mt B uB.1) ((frameMat _ _ ι).map (incA D)) = HMul.hMul ((frameMat _ _ ι).map (incA D)) (mt A uA.1))
    (h4 : mt B uB.1 *ᵥ (fun i => incA D (a i 0)) = fun i => incA D (a i 0)) :
    (∀ i (k : Fin A'.rank), fB'.1 i (Formalism.L2.Col.Br.iC r'.symm k) = (frameMat _ _ ι' * fA'.1) i k) ∧
    (∀ i, fB'.1 i (Formalism.L2.Col.Br.iL r'.symm) = a' i 0) ∧
    HMul.hMul (mt B' uB'.1) ((frameMat _ _ ι').map (incA D)) = HMul.hMul ((frameMat _ _ ι').map (incA D)) (mt A' uA'.1) ∧
    mt B' uB'.1 *ᵥ (fun i => incA D (a' i 0)) = fun i => incA D (a' i 0) := by sorry
