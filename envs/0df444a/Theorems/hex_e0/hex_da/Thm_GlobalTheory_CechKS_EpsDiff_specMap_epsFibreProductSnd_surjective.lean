-- Prove2me | Theorems.hex_e0.hex_da.Thm_GlobalTheory_CechKS_EpsDiff_specMap_epsFibreProductSnd_surjective
-- name    : GlobalTheory.CechKS.EpsDiff.specMap_epsFibreProductSnd_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:29:32.456486+00:00
-- url     : https://prove2.me/theorems/e0da1231-6f2c-5bf7-a803-23553f321c09
-- title:
--   Eps Diff: spec Map eps Fibre Product Snd surjective
-- statement:
--   The Eps Diff construction uses the spec Map eps Fibre Product Snd surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstOrderDeformationPointsDifferEpsAllOpens.lean#L90-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstOrderDeformationPointsDifferEpsAllOpens.lean#L90-L107

import Mathlib
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransl
import Definitions.hex_24.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChartPtChartPt
import Definitions.hex_90.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineHomOfField
import Definitions.hex_a1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstOrderDeformationPointsDifferEpsAllOpens
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_SS_WeakNeronEx_spMap_ev
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
open GlobalTheory.CechKS
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechKS GlobalTheory.CechKS.EpsDiff
open GlobalTheory.FlagMod (ev_spMap spMap_ev tau tau_le le_preimage_comp le_preimage_map)
variable {B : Type} [CommRing B]

theorem GlobalTheory.CechKS.EpsDiff.specMap_epsFibreProductSnd_surjective {ε : B} (hε : ε * ε = 0) : Function.Surjective (spMap (p2 ε)) := by sorry
