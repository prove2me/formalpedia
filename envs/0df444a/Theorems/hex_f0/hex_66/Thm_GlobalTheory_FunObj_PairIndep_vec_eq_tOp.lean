-- Prove2me | Theorems.hex_f0.hex_66.Thm_GlobalTheory_FunObj_PairIndep_vec_eq_tOp
-- name    : GlobalTheory.FunObj.PairIndep.vec_eq_tOp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:58:21.924732+00:00
-- url     : https://prove2.me/theorems/f066d98c-7a37-5b07-b21a-1d17ab61da1d
-- title:
--   Pair Indep: vec eq t Op
-- statement:
--   The Pair Indep construction uses the vec eq t Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridKernelPairingIndependentOfExpansion.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridKernelPairingIndependentOfExpansion.lean#L97-L108

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaAtOfVac
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_8b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaKernelSeriesUnique
import Definitions.hex_53.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearVanishOfProdVanishStatement
import Definitions.hex_4a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridKernelPairingIndependentOfExpansion
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.ChiGrid GlobalTheory.FunObj Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.PairIndep
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.FunObj.PairIndep.vec_eq_tOp {W : G.Weil} {U : Set T} {N : Std G U} (Z : Normal W N) {t : T} {p : Pair T} (hp : DefPair D.R.m p)
    {e : AE D} {d : FinDatum G t p} (he : d.e = e) (hz : d.z = 1) (hd : Z.HasVec d) :
    Z.vec d = tOp W Z p e d.fn ∧ tOp W Z p e d.fn ∈ thSub W p := by sorry
