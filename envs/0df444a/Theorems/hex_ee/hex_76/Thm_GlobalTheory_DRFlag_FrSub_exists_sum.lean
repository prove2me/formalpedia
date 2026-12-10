-- Prove2me | Theorems.hex_ee.hex_76.Thm_GlobalTheory_DRFlag_FrSub_exists_sum
-- name    : GlobalTheory.DRFlag.FrSub.exists_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T06:49:20.913717+00:00
-- url     : https://prove2.me/theorems/ee767a76-3416-56ce-a9b3-9f87d845aca4
-- title:
--   Fr Sub: exists sum
-- statement:
--   The Fr Sub construction uses the exists sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdaptedNextStepType.lean#L49-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdaptedNextStepType.lean#L49-L61

import Mathlib
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_0e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedNextStepType
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_60.hex_e0.Thm_GlobalTheory_CM_LatModel_exists_sum
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_07.hex_e5.Thm_GlobalTheory_Ex_StepInh_exists_sum
import Theorems.hex_b0.hex_0c.Thm_GlobalTheory_FieldBaseChange_IsExtension_exists_sum
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_69.hex_ec.Thm_GlobalTheory_LocTriv_exists_sum
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_SS_WeakNeronEx_spMap_ev
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_ba.hex_d1.Thm_GlobalTheory_SectionsProduct_exists_sum
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_4b.hex_95.Thm_GlobalTheory_UU_BoxSec_exists_sum
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_34.hex_96.Thm_GlobalTheory_WeierstrassCurve_exists_sum
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf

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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tau tau_le spMap_ev ev_res ev_spMap le_preimage_inf le_preimage_map le_preimage_mono le_preimage_comp tanPull initSpan mem_initSpan)
open GlobalTheory GlobalTheory.DRFlag GlobalTheory.DRFlag.FrSub
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N]
variable {n m k r : ℕ} (q : N →ₗ[K] (Fin m → K)) {u : Fin n → N} (hj : k + r + 1 ≤ n)

theorem GlobalTheory.DRFlag.FrSub.exists_sum (hq : ∀ v ∈ initSpan K u k, q v = 0) {v : N} (hv : v ∈ initSpan K u (k + r + 1)) :
    ∃ c : Fin (r + 1) → K, ∑ i, c i • q (u ⟨k + i, by omega⟩) = q v := by sorry
