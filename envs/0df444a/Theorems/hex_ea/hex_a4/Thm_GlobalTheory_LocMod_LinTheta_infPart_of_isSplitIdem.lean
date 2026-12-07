-- Prove2me | Theorems.hex_ea.hex_a4.Thm_GlobalTheory_LocMod_LinTheta_infPart_of_isSplitIdem
-- name    : GlobalTheory.LocMod.LinTheta.infPart_of_isSplitIdem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:07:28.458877+00:00
-- url     : https://prove2.me/theorems/eaa4344a-df33-56f1-ad65-dd5cdfbc6fce
-- title:
--   Lin Theta: inf Part of is Split Idem
-- statement:
--   The Lin Theta construction uses the inf Part of is Split Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsThetaFunSplitPlaceSchroedingerModel.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsThetaFunSplitPlaceSchroedingerModel.lean#L10-L17

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_05.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunSplitPlaceSchroedingerModel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.LinTheta

theorem GlobalTheory.LocMod.LinTheta.infPart_of_isSplitIdem {D : D7} {e : AE D} (he : IsSplitIdem D e) : infPart D e = 0 := by sorry
