-- Prove2me | Theorems.hex_df.hex_d0.Thm_GlobalTheory_Retract_connectedSpace
-- name    : GlobalTheory.Retract.connectedSpace
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T11:08:16.193734+00:00
-- url     : https://prove2.me/theorems/dfd00373-0313-4ac6-b8d1-c690da8a2808
-- title:
--   Retract: connected Space
-- statement:
--   The Retract construction uses the connected Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/LocallyOfFinitePresentation.lean#L250-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/LocallyOfFinitePresentation.lean#L250-L251

import Mathlib
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
open GlobalTheory GlobalTheory.Retract
variable {X Y : Scheme.{u}} {i : X ⟶ Y} {r : Y ⟶ X} (hir : i ≫ r = 𝟙 X)
include hir

theorem GlobalTheory.Retract.connectedSpace [ConnectedSpace Y] : ConnectedSpace X := by sorry
