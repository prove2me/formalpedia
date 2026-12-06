-- Prove2me | Theorems.hex_eb.hex_2e.Thm_PositivityTheory_Rg_BcB_CG_pTest_inf_le
-- name    : PositivityTheory.Rg.BcB.CG.pTest_inf_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:01.561038+00:00
-- url     : https://prove2.me/theorems/eb2ea2cb-9352-5502-974b-d6ea6a278ef9
-- title:
--   CG: p Test inf le
-- statement:
--   The CG construction uses the p Test inf le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PTestVeryCuspMulConst.lean#L191-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PTestVeryCuspMulConst.lean#L191-L200

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Definitions.hex_11.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestVeryCuspMulConst
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}

theorem PositivityTheory.Rg.BcB.CG.pTest_inf_le (x : GA E n) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, lg (gInf v x).val ≤ R) :
    pTestInfPart x ≤ Fintype.card (InfinitePlace E) * R ∧ pTestInfPart x⁻¹ ≤ Fintype.card (InfinitePlace E) * R := by sorry
