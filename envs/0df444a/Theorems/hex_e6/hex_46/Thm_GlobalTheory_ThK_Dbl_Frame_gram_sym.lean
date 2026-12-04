-- Prove2me | Theorems.hex_e6.hex_46.Thm_GlobalTheory_ThK_Dbl_Frame_gram_sym
-- name    : GlobalTheory.ThK.Dbl.Frame.gram_sym
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:13:12.010067+00:00
-- url     : https://prove2.me/theorems/e6466359-d012-5b58-a228-8d89001bbebc
-- title:
--   Frame: gram sym
-- statement:
--   The Frame construction uses the gram sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameA.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameA.lean#L32-L36

import Mathlib
import Definitions.hex_1a.hex_d6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtArch
import Definitions.hex_ac.hex_39.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameA
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
variable {S β : Type} [CommRing S] [Fintype β] [DecidableEq β]
omit [DecidableEq β]

theorem GlobalTheory.ThK.Dbl.Frame.gram_sym (c : S →+* S) (hc : ∀ z, c (c z) = z) {ε : S} {J : Matrix β β S} (hJ : (J.map c)ᵀ = ε • J) (g : Matrix β β S) :
    ((gᵀ * J * g.map c).map c)ᵀ = ε • (gᵀ * J * g.map c) := by sorry
