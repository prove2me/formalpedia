-- Prove2me | Theorems.hex_f0.hex_59.Thm_P2M_GlobalTheory_AscFin_LocCond_mul_mem_left__4bc9658e9bcb
-- name    : P2M_GlobalTheory_AscFin_LocCond_mul_mem_left__4bc9658e9bcb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:04:52.21627+00:00
-- url     : https://prove2.me/theorems/f059f1bf-e05a-5fbb-ba2e-f974afabd975
-- title:
--   P2 M Global Theory Asc Fin Loc Cond mul mem left  4bc9658e9bcb: P2 M Global Theory Asc Fin Loc Cond mul mem left  4bc9658e9bcb
-- statement:
--   The P2 M Global Theory Asc Fin Loc Cond mul mem left  4bc9658e9bcb construction uses the P2 M Global Theory Asc Fin Loc Cond mul mem left  4bc9658e9bcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlatMapNonvanishingConditionLocalise.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlatMapNonvanishingConditionLocalise.lean#L36-L39

import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_8e.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatMapNonvanishingConditionLocalise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.LocCond
variable {D : D7}

theorem P2M_GlobalTheory_AscFin_LocCond_mul_mem_left__4bc9658e9bcb {I : Ideal (AE D)} {m n k : ℕ} (E : Matrix (Fin m) (Fin n) (AE D))
    (Z : Matrix (Fin n) (Fin k) (AE D)) (hE : ∀ i j, E i j ∈ I) : ∀ i j, (E ⬝ Z) i j ∈ I := by sorry

alias «GlobalTheory».«AscFin».«LocCond».«mul_mem_left'» := P2M_GlobalTheory_AscFin_LocCond_mul_mem_left__4bc9658e9bcb
