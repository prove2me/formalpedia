-- Prove2me | Theorems.hex_e2.hex_ba.Thm_PositivityTheory_HtPt_Rh_tensorSpan_le
-- name    : PositivityTheory.HtPt.Rh.tensorSpan_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:48:29.662415+00:00
-- url     : https://prove2.me/theorems/e2ba7463-d80e-4e8f-8762-f3e784d46643
-- title:
--   Rh: tensor Span le
-- statement:
--   The Rh construction uses the tensor Span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TensorSpanLe.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TensorSpanLe.lean#L77-L85

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_5a.hex_4a.Def_ReciprocityTheory_DualLattices_MemSupOfRestrictToSubgroupMemSq
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
import Definitions.hex_1b.hex_2d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TensorSpanLe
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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh
open scoped TensorProduct Kronecker
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

theorem PositivityTheory.HtPt.Rh.tensorSpan_le (A : HopfOrder (C := C) R Q) {F : Q × Q → C} (hF : F ∈ tensorSpan R A.carrier) :
    (fun p : Q × Q => F (p.1, -p.2)) ∈ (ev A).range := by sorry
