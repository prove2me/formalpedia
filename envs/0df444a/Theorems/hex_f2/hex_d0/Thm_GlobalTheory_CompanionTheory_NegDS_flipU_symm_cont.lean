-- Prove2me | Theorems.hex_f2.hex_d0.Thm_GlobalTheory_CompanionTheory_NegDS_flipU_symm_cont
-- name    : GlobalTheory.CompanionTheory.NegDS.flipU_symm_cont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:14:33.247888+00:00
-- url     : https://prove2.me/theorems/f2d0cf55-3745-5bac-9c6a-f4b2bf61fe3a
-- title:
--   Neg DS: flip U symm cont
-- statement:
--   The Neg DS construction uses the flip U symm cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlipUSymmCont.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlipUSymmCont.lean#L83-L84

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_33.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlipUSymmCont
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NegDS
variable {n : ℕ} {ε ε' : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.NegDS.flipU_symm_cont (he : ∀ a, ε' a = !ε a) : Continuous (flipU he).symm := by sorry
