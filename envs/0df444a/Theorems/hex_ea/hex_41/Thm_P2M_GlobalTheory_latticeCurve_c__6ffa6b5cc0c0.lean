-- Prove2me | Theorems.hex_ea.hex_41.Thm_P2M_GlobalTheory_latticeCurve_c__6ffa6b5cc0c0
-- name    : P2M_GlobalTheory_latticeCurve_c__6ffa6b5cc0c0
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:08:33.981372+00:00
-- url     : https://prove2.me/theorems/ea414108-fa5c-4f26-919c-ac8ab696363d
-- title:
--   P2 M Global Theory lattice Curve c  6ffa6b5cc0c0: P2 M Global Theory lattice Curve c  6ffa6b5cc0c0
-- statement:
--   The P2 M Global Theory lattice Curve c  6ffa6b5cc0c0 construction uses the P2 M Global Theory lattice Curve c  6ffa6b5cc0c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsVariableChangeEqLatticeCurve.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsVariableChangeEqLatticeCurve.lean#L17-L19

import Mathlib
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm MatrixGroups Filter EisensteinSeries
open scoped Real Topology
noncomputable section
open GlobalTheory

theorem P2M_GlobalTheory_latticeCurve_c__6ffa6b5cc0c0 (L : PeriodPair) : (latticeCurve L).c₄ = 12 * L.g₂ := by sorry

alias «GlobalTheory».«latticeCurve_c₄» := P2M_GlobalTheory_latticeCurve_c__6ffa6b5cc0c0
