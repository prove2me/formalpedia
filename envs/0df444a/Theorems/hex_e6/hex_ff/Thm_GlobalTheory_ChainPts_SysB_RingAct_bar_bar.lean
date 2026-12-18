-- Prove2me | Theorems.hex_e6.hex_ff.Thm_GlobalTheory_ChainPts_SysB_RingAct_bar_bar
-- name    : GlobalTheory.ChainPts.SysB.RingAct.bar_bar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:50:13.432182+00:00
-- url     : https://prove2.me/theorems/e6ff42d6-c4fb-5117-8965-e43b36e57791
-- title:
--   Ring Act: bar bar
-- statement:
--   The Ring Act construction uses the bar bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarSmulDualVec.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarSmulDualVec.lean#L109-L111

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarSmulDualVec
import Theorems.hex_d4.hex_9c.Thm_GlobalTheory_ChainPts_DualPres_bar_bar
import Theorems.hex_ac.hex_f7.Thm_GlobalTheory_CompRat_ConjIsometry_bar_bar
import Theorems.hex_6a.hex_6c.Thm_GlobalTheory_HeckeTate_bar_bar
import Theorems.hex_d4.hex_69.Thm_GlobalTheory_LevelPairing_bar_bar
import Theorems.hex_b1.hex_93.Thm_GlobalTheory_NormOneChar_bar_bar
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_SW_Lev_bar_bar
import Theorems.hex_2e.hex_7f.Thm_GlobalTheory_SimMb_bar_bar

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
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain
open GlobalTheory.PDivGroup GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingAct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}

theorem GlobalTheory.ChainPts.SysB.RingAct.bar_bar (a : 𝓞 E) : H.bar (H.bar a) = a := by sorry
