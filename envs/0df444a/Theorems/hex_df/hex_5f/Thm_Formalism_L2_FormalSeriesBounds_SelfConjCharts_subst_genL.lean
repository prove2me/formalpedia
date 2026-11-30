-- Prove2me | Theorems.hex_df.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_subst_genL
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.subst_genL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:43:27.96442+00:00
-- url     : https://prove2.me/theorems/df5f2677-1e49-587f-b179-2950595ada46
-- title:
--   Self Conj Charts: subst gen L
-- statement:
--   The Self Conj Charts construction uses the subst gen L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L126-L133

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.subst_genL {ρ : Type} {b : κ ⊕ Unit → MvPowerSeries ρ C} (hb : ∀ s, MvPowerSeries.constantCoeff (b s) = 0)
    (f : PowerSeries C) : MvPowerSeries.subst b (genL κ f) = PowerSeries.subst (b (Sum.inr ())) f := by sorry
