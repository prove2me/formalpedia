-- Prove2me | Theorems.hex_ff.hex_c2.Thm_PositivityTheory_Rg_BcB_E_E3_fintype_wl_le
-- name    : PositivityTheory.Rg.BcB.E.E3.fintype.wl_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:38:13.501633+00:00
-- url     : https://prove2.me/theorems/ffc2e3f6-021f-54d0-8712-60992288bad4
-- title:
--   fintype: wl le
-- statement:
--   The fintype construction uses the wl le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/FiniteTypes/FintypeHolds.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/FiniteTypes/FintypeHolds.lean#L21-L22

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_b9.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_FiniteTypes_FintypeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open PositivityTheory.Rg.BcB.E.E3.fintype
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
omit [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.E.E3.fintype.wl_le (W : Submodule ℂ (Kinf E N → ℂ)) : Wl W ≤ W := by sorry
