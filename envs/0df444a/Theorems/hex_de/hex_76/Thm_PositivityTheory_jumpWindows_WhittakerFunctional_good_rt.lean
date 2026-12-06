-- Prove2me | Theorems.hex_de.hex_76.Thm_PositivityTheory_jumpWindows_WhittakerFunctional_good_rt
-- name    : PositivityTheory.jumpWindows.WhittakerFunctional.good_rt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:15:02.791111+00:00
-- url     : https://prove2.me/theorems/de760fdd-3a77-5706-b9a5-e9816da96041
-- title:
--   Whittaker Functional: good rt
-- statement:
--   The Whittaker Functional construction uses the good rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/WhittakerFunctional.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/WhittakerFunctional.lean#L71-L77

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_57.hex_62.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerFunctional
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open GlobalTheory.CuspRep.Generic
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.WhittakerFunctional
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}

theorem PositivityTheory.jumpWindows.WhittakerFunctional.good_rt {m : ℕ} {f : GA E a → ℂ} (hf : Good ψ m f) (h : GA E a) : Good ψ m (fun x => f (x * h)) := by sorry
