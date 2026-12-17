-- Prove2me | Theorems.hex_e9.hex_1d.Thm_GlobalTheory_Mean4O_CoverInt_chernInt_cover
-- name    : GlobalTheory.Mean4O.CoverInt.chernInt_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:30:13.806426+00:00
-- url     : https://prove2.me/theorems/e91d25bd-8c94-5e59-bfdd-5bdf449e6c56
-- title:
--   Cover Int: chern Int cover
-- statement:
--   The Cover Int construction uses the chern Int cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChIntPullbackEqMongeAmpere.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChIntPullbackEqMongeAmpere.lean#L22-L52

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_a1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentMapContinuousSurjectiveStatement
import Definitions.hex_03.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2DbarChartMeasureTransferStatement
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedChartHolomorphicCompatStatement
import Definitions.hex_94.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqDifferencePotentialMeasuresStatement
import Definitions.hex_18.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationChartCompatStatement
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedNullSetChartsStatement
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntPullbackEqMongeAmpere
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverInt
open MeasureTheory GlobalTheory.ChartGlue

theorem GlobalTheory.Mean4O.CoverInt.chernInt_cover {F : Type} [Field F] [NumberField F] {Y : Var F} {V : Cover Y} {e : ℕ} {M : Man e}
    {I : ManIs M Y} {ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)} {π : ∀ σ, CxPts V.p σ → M.X (ε σ)} (hdim : Y.dim = e)
    (hD : V.IsDown I ε π) {L : HermLB V.p} {P : M.Pot} (hP : ∀ a, IsPotential (M.A a) (P a)) (hH : HessRel ε π L P)
    {f : M.Fun} (hf : M.Smooth f) (σ : 𝓞 F →+* ℂ) :
    (L.φ σ).chernInt e Set.univ (M.pull ε π f σ) = V.deg * mInt (M.A (ε σ)) (fun _ => P (ε σ)) (f (ε σ)) := by sorry
