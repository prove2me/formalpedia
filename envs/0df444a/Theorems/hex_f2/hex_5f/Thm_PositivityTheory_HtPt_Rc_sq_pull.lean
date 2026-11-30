-- Prove2me | Theorems.hex_f2.hex_5f.Thm_PositivityTheory_HtPt_Rc_sq_pull
-- name    : PositivityTheory.HtPt.Rc.sq_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:22:06.187059+00:00
-- url     : https://prove2.me/theorems/f25f1cfa-390e-45dc-a8d5-be100e9a4e2d
-- title:
--   Rc: sq pull
-- statement:
--   The Rc construction uses the sq pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RangeSubtypeEq.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RangeSubtypeEq.lean#L84-L91

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {X N Q : Type} [AddCommGroup X] [AddCommGroup N] [AddCommGroup Q]

theorem PositivityTheory.HtPt.Rc.sq_pull (φ : X →+ N) (M : Submodule R (N → C)) (M' : Submodule R (X → C))
    (h : ∀ g ∈ M, LinearMap.funLeft R C φ g ∈ M') {g : N → C} (hg : g ∈ sqIdeal (augIdeal M)) :
    LinearMap.funLeft R C φ g ∈ sqIdeal (augIdeal M') := by sorry
