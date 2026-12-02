-- Prove2me | Theorems.hex_e2.hex_b1.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_sbHalf_actPull
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.sbHalf_actPull
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:34.626133+00:00
-- url     : https://prove2.me/theorems/e2b183b9-cd35-5f1f-8f21-e7ad25e1c98c
-- title:
--   Level Group Lemmas: sb Half act Pull
-- statement:
--   The Level Group Lemmas construction uses the sb Half act Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ActsLinOfSplitLin.lean#L81-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ActsLinOfSplitLin.lean#L81-L95

import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.LevelGroupLemmas.sbHalf_actPull {S T : HSp D} {e : AE D} {Λ : AddSubgroup (WO S T)} (p : GA D S × GA D T)
    (hΛ : ∀ t, IsHalf e t → (actO S T p.1⁻¹ p.2⁻¹ t ∈ Λ ↔ t ∈ Λ)) {Φ : WO S T → ℂ} (hΦ : IsSBHalf e Λ Φ) :
    IsSBHalf e Λ (actPull p Φ) := by sorry
