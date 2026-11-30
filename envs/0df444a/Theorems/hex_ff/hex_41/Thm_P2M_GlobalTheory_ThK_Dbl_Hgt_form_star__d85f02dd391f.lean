-- Prove2me | Theorems.hex_ff.hex_41.Thm_P2M_GlobalTheory_ThK_Dbl_Hgt_form_star__d85f02dd391f
-- name    : P2M_GlobalTheory_ThK_Dbl_Hgt_form_star__d85f02dd391f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T01:26:40.837432+00:00
-- url     : https://prove2.me/theorems/ff418031-75d9-5228-8461-d67afdac6ceb
-- title:
--   P2 M Global Theory Th K Dbl Hgt form star  d85f02dd391f: P2 M Global Theory Th K Dbl Hgt form star  d85f02dd391f
-- statement:
--   The P2 M Global Theory Th K Dbl Hgt form star  d85f02dd391f construction uses the P2 M Global Theory Th K Dbl Hgt form star  d85f02dd391f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtWitt.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtWitt.lean#L15-L18

import Mathlib
import Definitions.hex_e9.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasIwasawaOfFrame
import Definitions.hex_13.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtWitt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.CompanionTheory.IwaDbl.FrameCore GlobalTheory.CompanionTheory.WittOrbit GlobalTheory.WeilM Matrix
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
variable {S : Type} [CommRing S] {c : S →ₐ[ℤ] S} {A : Subring S} {ε : S}

theorem P2M_GlobalTheory_ThK_Dbl_Hgt_form_star__d85f02dd391f {l m n : Type} [Fintype m] (hc : ∀ z, c (c z) = z) {H : Matrix m m S} (hH : (H.map c)ᵀ = ε • H)
    (X : Matrix m l S) (Y : Matrix m n S) : ((Xᵀ * H * Y.map c).map c)ᵀ = ε • (Yᵀ * H * X.map c) := by sorry

alias «GlobalTheory».«ThK».«Dbl».«Hgt».«form_star'» := P2M_GlobalTheory_ThK_Dbl_Hgt_form_star__d85f02dd391f
