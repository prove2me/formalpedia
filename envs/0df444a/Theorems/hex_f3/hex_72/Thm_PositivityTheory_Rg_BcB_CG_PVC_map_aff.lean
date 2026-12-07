-- Prove2me | Theorems.hex_f3.hex_72.Thm_PositivityTheory_Rg_BcB_CG_PVC_map_aff
-- name    : PositivityTheory.Rg.BcB.CG.PVC.map_aff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:13.806902+00:00
-- url     : https://prove2.me/theorems/f372e6cc-ef27-5f9c-ada5-37134a71bcca
-- title:
--   PVC: map aff
-- statement:
--   The PVC construction uses the map aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/TrMulComm.lean#L103-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/TrMulComm.lean#L103-L134

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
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
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.PVC
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}

theorem PositivityTheory.Rg.BcB.CG.PVC.map_aff [MeasurableSpace (nilrad W₁ W₂)] [BorelSpace (nilrad W₁ W₂)] (ν : Measure (nilrad W₁ W₂))
    [ν.IsAddHaarMeasure] (Y : nilrad W₁ W₂) :
    Measure.map (fun X : nilrad W₁ W₂ =>
      (⟨Y.1 + (X.1 + Y.1 * X.1), add_mem Y.2 (add_mem X.2 (nil_mul_mem Y.2 X.2))⟩ : nilrad W₁ W₂)) ν = ν := by sorry
