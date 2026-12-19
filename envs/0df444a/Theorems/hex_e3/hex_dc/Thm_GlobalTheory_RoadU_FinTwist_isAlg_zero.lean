-- Prove2me | Theorems.hex_e3.hex_dc.Thm_GlobalTheory_RoadU_FinTwist_isAlg_zero
-- name    : GlobalTheory.RoadU.FinTwist.isAlg_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:41:49.699484+00:00
-- url     : https://prove2.me/theorems/e3dc0c23-9859-53f7-83b8-dbd3e1e53d68
-- title:
--   Fin Twist: is Alg zero
-- statement:
--   The Fin Twist construction uses the is Alg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteOrderTwists.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteOrderTwists.lean#L27-L33

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_PureDegreeZero
import Definitions.hex_b6.hex_bc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TaylorYoshidaSquareIntegrable_75c2662ba47c8a89
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodConjSelfDualTwistSplitUnramified
import Definitions.hex_14.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_QuadraticTwists_AttTwist
import Definitions.hex_2a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeLAdicCharacterAndPrincipalIdealSt
import Definitions.hex_b8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamOfLadicRepTwistDetAwayFromL
import Definitions.hex_da.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharLocalComponentExistsUniqueUnitary
import Definitions.hex_58.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteOrderTwists
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RoadU GlobalTheory.RoadU.FinTwist
open GlobalTheory.ContraPair GlobalTheory.HeightCounting.Blocks

theorem GlobalTheory.RoadU.FinTwist.isAlg_zero {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {κ : HChar K} {m : ℕ} (hm : 0 < m)
    (h : κ ^ m = 1) : κ.IsAlg 0 := by sorry
