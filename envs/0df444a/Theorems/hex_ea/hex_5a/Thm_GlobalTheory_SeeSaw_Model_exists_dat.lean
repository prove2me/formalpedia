-- Prove2me | Theorems.hex_ea.hex_5a.Thm_GlobalTheory_SeeSaw_Model_exists_dat
-- name    : GlobalTheory.SeeSaw.Model.exists_dat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:47:41.617855+00:00
-- url     : https://prove2.me/theorems/ea5afdc1-0eaf-5e2e-b174-7a4da2e23992
-- title:
--   Model: exists dat
-- statement:
--   The Model construction uses the exists dat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsDatOfTower.lean#L196-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsDatOfTower.lean#L196-L240

import Mathlib
import Definitions.hex_8e.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_JointSmooth
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOMemFinSub
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsFinCombSingleZero
import Definitions.hex_dd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthDec
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_68.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSpacesIsometricOfRankSignature
import Definitions.hex_9f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TowerIsChain
import Definitions.hex_cc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDatOfTower
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.Model
variable {D : D7}
open GlobalTheory.ChainOnto (Com PiLocalization₂)

theorem GlobalTheory.SeeSaw.Model.exists_dat (g : Geo D) (u : D.what₂.Word) (p : ∀ j, GlobalTheory.ChainOnto.Step g.c (g.st j) (g.st (j + 1)))
    (pT : ∀ j, j + 2 * 0 + 2 = D.R.m → GlobalTheory.ChainOnto.Step g.c (g.st (j + 1)) g.top.st)
    (hc : g.c.Is) (hst : ∀ j, j < D.R.m → (g.st j).Is g.c j) (htop : g.top.st.Is g.c D.R.m)
    (hp : ∀ j, j + 1 < D.R.m → (p j).Is (j + 1)) (hpT : ∀ j h, (pT j h).Is D.R.m)
    (t : ∀ j, GA D (g.st j).V) (ht : ∀ j, t j ∈ GfC (g.st j).V) (Ram : ∀ j, Submodule ℂ (Col D u j))
    (S : ∀ j, Col D u j →ₗ[ℂ] Col D u j) (rd : ∀ j, Col D u j → (D.mem u).C.Y j → GA D (D.sp.X j) → ℂ)
    (eT : (D.mem u).P.Mt → g.top.st.CC g.c) :
    ∃ d : Dat D u, d.Base ∧ d.toGeo = g ∧ d.Ram = Ram ∧ d.S = S ∧ d.rd = rd ∧ HEq d.t t ∧ HEq d.eT eT ∧
      ∀ j, j < D.R.m → (d.k j).vac ≠ 0 ∧ (d.k j).c ≠ 0 := by sorry
