-- Prove2me | Theorems.hex_e6.hex_65.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_side_bound
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.side_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:39:34.791926+00:00
-- url     : https://prove2.me/theorems/e66518f9-dbec-5867-a66f-12b47be214b3
-- title:
--   Lim5: side bound
-- statement:
--   The Lim5 construction uses the side bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/Bounds.lean#L32-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/Bounds.lean#L32-L72

import Definitions.hex_c4.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_LengthTwistsOfStrip
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_88.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_Bounds
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.side_bound {n : ℕ} (hn : 0 < n) (m m₁ : (E →+* ℂ) → Multiset ℂ) (w : ℂ) (R C : ℝ)
    (hcard : ∀ τ, Multiset.card (m₁ τ) = n) (hle : ∀ τ, (m₁ τ).map (· + w) ≤ m τ) (hR : ∀ τ, ∀ x ∈ m τ, ‖x‖ ≤ R)
    (hC : ‖∑ τ, (m₁ τ).sum‖ ≤ C) : ‖w‖ ≤ R + |C| ∧ ∀ τ, ∀ x ∈ m₁ τ, ‖x‖ ≤ 2 * R + |C| := by sorry
