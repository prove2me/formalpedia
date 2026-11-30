-- Prove2me | Theorems.hex_fb.hex_4c.Thm_PositivityTheory_HtPt_Flagb_mem_span_of_dual
-- name    : PositivityTheory.HtPt.Flagb.mem_span_of_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:36.949807+00:00
-- url     : https://prove2.me/theorems/fb4c1f9c-cc79-4a87-997c-75c5c6b0d04b
-- title:
--   Flagb: mem span of dual
-- statement:
--   The Flagb construction uses the mem span of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbLoc.lean#L63-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbLoc.lean#L63-L81

import Mathlib
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
import Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open AlgebraicGeometry CategoryTheory NumberField GlobalTheory.CompanionTheory.Ar
variable {Ω L : Type} [Field Ω] [AddCommGroup L] [Module Ω L]

theorem PositivityTheory.HtPt.Flagb.mem_span_of_dual {V : Type} [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V] (R : Subring Ω) {r : ℕ}
    (f : Fin r → Module.Dual Ω V) (hf : LinearIndependent Ω f) (hs : Submodule.span Ω (Set.range f) = ⊤)
    (u : Module.Dual Ω V) (hu : ∀ e : V, (∀ j, f j e ∈ R) → u e ∈ R) : u ∈ Submodule.span R (Set.range f) := by sorry
