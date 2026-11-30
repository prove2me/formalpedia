-- Prove2me | Theorems.hex_f5.hex_64.Thm_PositivityTheory_HtPt_Rc_fg_inf_comap
-- name    : PositivityTheory.HtPt.Rc.fg_inf_comap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:15:28.010717+00:00
-- url     : https://prove2.me/theorems/f56488b5-48da-4b94-980e-c9e2175acaa8
-- title:
--   Rc: fg inf comap
-- statement:
--   The Rc construction uses the fg inf comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HasLenOfEquiv.lean#L78-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HasLenOfEquiv.lean#L78-L100

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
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
open ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}

theorem PositivityTheory.HtPt.Rc.fg_inf_comap (hv : v.Integers R) {V Y : Type} [AddCommGroup V] [Module R V]
    (A : Submodule R V) (hA : A.FG) (φ : V →ₗ[R] (Y → C)) (B : Submodule R (Y → C)) (hB : B.FG) :
    (A ⊓ B.comap φ).FG := by sorry
