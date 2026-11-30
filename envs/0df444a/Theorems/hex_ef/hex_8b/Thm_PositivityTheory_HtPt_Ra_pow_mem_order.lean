-- Prove2me | Theorems.hex_ef.hex_8b.Thm_PositivityTheory_HtPt_Ra_pow_mem_order
-- name    : PositivityTheory.HtPt.Ra.pow_mem_order
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:27:29.817814+00:00
-- url     : https://prove2.me/theorems/ef8b1b9e-912a-49e6-8a3c-11fd3ce19010
-- title:
--   Ra: pow mem order
-- statement:
--   The Ra construction uses the pow mem order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaCpaf.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaCpaf.lean#L28-L33

import Definitions.hex_76.hex_01.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaChar
import Definitions.hex_67.hex_0d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaTlog
import Definitions.hex_56.hex_b6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaCpaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ra
variable {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C]

theorem PositivityTheory.HtPt.Ra.pow_mem_order {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (A : HopfOrder (C := C) R N) {f : N → C} (hf : f ∈ A.carrier) (k : ℕ) :
    f ^ k ∈ A.carrier := by sorry
