-- Prove2me | Theorems.hex_f0.hex_6c.Thm_GlobalTheory_CocyclePow_exists_series
-- name    : GlobalTheory.CocyclePow.exists_series
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:48:47.722981+00:00
-- url     : https://prove2.me/theorems/f06c5061-737f-5bd3-8e91-18c4672c9fc2
-- title:
--   Cocycle Pow: exists series
-- statement:
--   The Cocycle Pow construction uses the exists series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupCocycleLthPowerCoboundaryModMaximal.lean#L326-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupCocycleLthPowerCoboundaryModMaximal.lean#L326-L374

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_68.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximal
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowVal GlobalTheory.RowVal.EndCalc ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
open GlobalTheory GlobalTheory.CocyclePow
open MvPowerSeries
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}

theorem GlobalTheory.CocyclePow.exists_series [CharZero C] (H : RLaw X V) {γ : κ → PowerSeries C} (hγ : IsCv V γ) :
    ∃ F : MvPowerSeries (Option (Fin 2 × κ)) C, constantCoeff F = 0 ∧ IntS V (mvExp F) ∧
      (∀ n, PowerSeries.coeff n (optionEquivLeft _ C F) = - cob X (hCoef X γ n)) ∧
      PowerSeries.coeff 1 (optionEquivLeft _ C F) = c2 X fun i => PowerSeries.coeff 1 (γ i) := by sorry
