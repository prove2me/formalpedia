-- Prove2me | Theorems.hex_fd.hex_f3.Thm_GlobalTheory_NormalFamily_eigenspace_isOrtho
-- name    : GlobalTheory.NormalFamily.eigenspace_isOrtho
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:34:06.758097+00:00
-- url     : https://prove2.me/theorems/fdf36558-9fed-573b-b43b-51bc332c9e7c
-- title:
--   Normal Family: eigenspace is Ortho
-- statement:
--   The Normal Family construction uses the eigenspace is Ortho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormalFamilyOrthogonalDecomposition.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormalFamilyOrthogonalDecomposition.lean#L52-L63

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
open GlobalTheory.NormalFamily
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem GlobalTheory.NormalFamily.eigenspace_isOrtho {T : Module.End ℂ E} (h : Commute T (LinearMap.adjoint T)) {a b : ℂ}
    (hab : a ≠ b) : T.eigenspace a ⟂ T.eigenspace b := by sorry
