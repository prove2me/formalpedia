-- Prove2me | Theorems.hex_e1.hex_1b.Thm_GlobalTheory_FinGL_SortWh_mem_eig
-- name    : GlobalTheory.FinGL.SortWh.mem_eig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:14:26.549137+00:00
-- url     : https://prove2.me/theorems/e11b123c-fb1e-50a0-9485-3feac7733c30
-- title:
--   Sort Wh: mem eig
-- statement:
--   The Sort Wh construction uses the mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoindEigenSortingPermEqLeviWhittaker.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoindEigenSortingPermEqLeviWhittaker.lean#L10-L12

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_d3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenSortingPermEqLeviWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.SortWh
open GlobalTheory.FinGL Formalism.L2.DIV Module

theorem GlobalTheory.FinGL.SortWh.mem_eig {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V) (S : Set G) (χ : G → ℂ)
    (v : V) : v ∈ eig τ S χ ↔ ∀ g ∈ S, τ g v = χ g • v := by sorry
