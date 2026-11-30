-- Prove2me | Theorems.hex_dc.hex_02.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_smulA_apply
-- name    : PositivityTheory.RgUd.T.Desc.SLT.Bi.smulA_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:12:01.429504+00:00
-- url     : https://prove2.me/theorems/dc022c95-5716-55d6-81ef-54986fc47dff
-- title:
--   Bi: smul A apply
-- statement:
--   The Bi construction uses the smul A apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/ValuationPiNeZero.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/ValuationPiNeZero.lean#L44-L44

import Definitions.hex_b0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_OpenSlice
import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Desc.SLT.Bi.smulA_apply (c : k) (x : Matrix (Fin n) (Fin n) k) : smulA c x = c • x := by sorry

attribute [defeq] PositivityTheory.RgUd.T.Desc.SLT.Bi.smulA_apply
