-- Prove2me | Theorems.hex_e9.hex_ac.Thm_PositivityTheory_HtPt_Re_stabadd
-- name    : PositivityTheory.HtPt.Re.stabadd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:28:21.374262+00:00
-- url     : https://prove2.me/theorems/e9accbcf-a41a-5d07-82c5-afbd8ad532e5
-- title:
--   Re: stabadd
-- statement:
--   The Re construction uses the stabadd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReBase.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReBase.lean#L18-L32

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re

theorem PositivityTheory.HtPt.Re.stabadd : ∀ (C : Type) [Field C] (R : Type) [CommRing R] [Algebra R C], ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], ∀ (N' : Type) [AddCommGroup N'] [Fintype N'] [DecidableEq N'], ∀ (AA : HopfOrder (C := C) R N) (AA' : HopfOrder (C := C) R N') (e e' : N →+ N'), (∀ g ∈ AA'.carrier, (fun x => g (e x)) ∈ AA.carrier) → (∀ g ∈ AA'.carrier, (fun x => g (e' x)) ∈ AA.carrier) → (∀ g ∈ AA'.carrier, (fun x => g (e x + e' x)) ∈ AA.carrier) ∧ (∀ g ∈ AA'.carrier, (fun x => g (e x - e' x)) ∈ AA.carrier) := by sorry
