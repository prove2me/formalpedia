-- Prove2me | Theorems.hex_dd.hex_cf.Thm_GlobalTheory_BumpMixQuasi_pair_sub_left
-- name    : GlobalTheory.BumpMixQuasi.pair_sub_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:23:26.859576+00:00
-- url     : https://prove2.me/theorems/ddcf536e-878e-5e18-911c-033397eb2237
-- title:
--   Bump Mix Quasi: pair sub left
-- statement:
--   The Bump Mix Quasi construction uses the pair sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PoincareSumOverRationalHomThetaLawZeroCore.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PoincareSumOverRationalHomThetaLawZeroCore.lean#L32-L34

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionSumMulMiddleCoordinate
import Definitions.hex_bf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSumOverRationalHomThetaLawZeroCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.BumpMix
open GlobalTheory GlobalTheory.BumpMixQuasi
variable {D : D7}

theorem GlobalTheory.BumpMixQuasi.pair_sub_left (T : HSp D) {ρ : ℕ} (x x' a : Mx D T.rank ρ) :
    trHalf D (pairS T (x - x') a) = trHalf D (pairS T x a) - trHalf D (pairS T x' a) := by sorry
