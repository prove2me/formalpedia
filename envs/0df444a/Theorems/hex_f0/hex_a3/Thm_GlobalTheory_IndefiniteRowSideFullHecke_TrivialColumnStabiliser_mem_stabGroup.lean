-- Prove2me | Theorems.hex_f0.hex_a3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TrivialColumnStabiliser_mem_stabGroup
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser.mem_stabGroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:07:15.258976+00:00
-- url     : https://prove2.me/theorems/f0a3c99e-d2e2-57d5-8b1a-4fdf6c08161e
-- title:
--   Trivial Column Stabiliser: mem stab Group
-- statement:
--   The Trivial Column Stabiliser construction uses the mem stab Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/TrivialColumnStabiliser.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/TrivialColumnStabiliser.lean#L36-L44

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice
open scoped TensorProduct

theorem GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser.mem_stabGroup (D : D7) (Lv : LevelData D) (u : D.what₂.Word)
    (y γ : GL (Fin D.R.k) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) :
    γ ∈ stabGroup D Lv u y ↔ γ ∈ GRat D ∧ y⁻¹ * γ * y ∈ colU D Lv u := by sorry
