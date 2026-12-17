-- Prove2me | Theorems.hex_e7.hex_8b.Thm_GlobalTheory_Mean4O_OnModel_inv_of_pull
-- name    : GlobalTheory.Mean4O.OnModel.inv_of_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:02:04.406083+00:00
-- url     : https://prove2.me/theorems/e78b9d2f-a757-5f0e-9f0b-dc581999ff46
-- title:
--   On Model: inv of pull
-- statement:
--   The On Model construction uses the inv of pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedOfIsAlgPt.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedOfIsAlgPt.lean#L59-L68

import Mathlib
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraic
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_a1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentMapContinuousSurjectiveStatement
import Definitions.hex_88.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAtStatement
import Definitions.hex_5a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightDualAndLinearCombStatement
import Definitions.hex_d2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquidistributionAverageOverOrbitStatement
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetricStatement
import Definitions.hex_ad.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPointNormPowEqStatement
import Definitions.hex_89.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntInvariantUnderConjugationStatement
import Definitions.hex_2b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntAddFunctionsStatement
import Definitions.hex_79.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumericalIntersectionSmoothPullbackStatement
import Definitions.hex_8b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvariantNormPotentialCombStatement
import Definitions.hex_da.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjSymmetricSmoothFunctionStatement
import Definitions.hex_2b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedOfIsAlgPt
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.OnModel
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {V : Cover Y} {e : ℕ} {M : Man e} {I : ManIs M Y}
  {ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)} {π : ∀ σ, CxPts V.p σ → M.X (ε σ)}

theorem GlobalTheory.Mean4O.OnModel.inv_of_pull (hd : V.IsDown I ε π) (hs : ∀ σ, Function.Surjective (π σ)) {u : M.Fun}
    (hc : ∀ σ σ', (Weight.ofFun (M.pull ε π u σ)).IsConj (Weight.ofFun (M.pull ε π u σ')))
    (a a' : Fin (M.n + 1)) (x : M.X a) (x' : M.X a') (h : (I.pt a' x').1 = spMap (starRingEnd ℂ) ≫ (I.pt a x).1) :
    u a' x' = u a x := by sorry
