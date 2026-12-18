-- Prove2me | Theorems.hex_f6.hex_39.Thm_GlobalTheory_VertObj_vertDeg
-- name    : GlobalTheory.VertObj.vertDeg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:19:18.886334+00:00
-- url     : https://prove2.me/theorems/f639a783-2ac8-5155-a0d7-7a0bd3147e3f
-- title:
--   Vert Obj: vert Deg
-- statement:
--   The Vert Obj construction uses the vert Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalBoundOnObjects.lean#L160-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalBoundOnObjects.lean#L160-L169

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivPredLeReal
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FRSubEqTopSub
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_01.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCoverStatement
import Definitions.hex_d5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegreeStatement
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_bd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExistsStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithClassFormPropertiesStatement
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormPullbackDegreeStatement
import Definitions.hex_ff.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCoversStatement
import Definitions.hex_9a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreTwistExistsStatement
import Definitions.hex_20.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBoundStatement
import Definitions.hex_d6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLogBoundPrimeWeightsStatement
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormVanishTrivialMetricStatement
import Definitions.hex_cf.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreOfNormsPowerStatement
import Definitions.hex_16.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverAntitoneCombStatement
import Definitions.hex_a3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalBoundOnObjects
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_d7.hex_6b.Thm_GlobalTheory_GeoGraft_Keeps_num
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
noncomputable section
open GlobalTheory GlobalTheory.VertObj
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.VertObj.vertDeg (hP : Hypotheses2) (V : Cover Y) {D : ℕ} (hD : Y.dim = D) (num : Form (Cl V.p) D) (hn : IsArForm D num)
    (A A' : Adl (cxSt F) Y) (L L' : HermLB V.p) (k k' : ℕ) (e : A' = { A with lg := A'.lg }) (h : Reads V A L k)
    (h' : Reads V A' L' k') (v : Fin D → Cl V.p) (j : Fin D) :
    num (Fin.cons (cl (oneB V.p)) (Function.update v j ((k' : ℝ) • cl L - (k : ℝ) • cl L'))) = 0 := by sorry
