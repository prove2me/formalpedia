-- Prove2me | Theorems.hex_e8.hex_7a.Thm_GlobalTheory_DoubleCosetAdjoint_rel_iff
-- name    : GlobalTheory.DoubleCosetAdjoint.rel_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:58.742205+00:00
-- url     : https://prove2.me/theorems/e87ae786-e2bb-596d-b3a8-921c4a7db359
-- title:
--   Double Coset Adjoint: rel iff
-- statement:
--   The Double Coset Adjoint construction uses the rel iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicInnerDoubleCosetOpAdjoint.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicInnerDoubleCosetOpAdjoint.lean#L20-L29

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightedFibreSumsEq
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicInnerDoubleCosetOpAdjoint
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
open GlobalTheory.DoubleCosetAdjoint
variable {G : Type} [Group G]

theorem GlobalTheory.DoubleCosetAdjoint.rel_iff {J L : Subgroup G} {x : G} {A : Finset G} (hL : ∀ a ∈ A, a ∈ L) (hA : IsDC J x A)
    (y : G) (v : G ⧸ J) : Rel J L x (y : G ⧸ J) v ↔ ∃ a ∈ A, v = ((y * a : G) : G ⧸ J) := by sorry
