-- Prove2me | Theorems.hex_ed.hex_ab.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_gU_lower
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.gU_lower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:00:17.870021+00:00
-- url     : https://prove2.me/theorems/edab49d0-ec6f-59ff-a4f8-6eeebb04ebf0
-- title:
--   St: g U lower
-- statement:
--   The St construction uses the g U lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L308-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L308-L343

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
open Classical

theorem Formalism.MainNotions.AuxBlock8.Pf.St.gU_lower (X : Inst D L) (K : Consts) (P : ParameterChoice' D L) {a b : HH D → ℤ} (hW : InWin L a b) {p : ℕ}
    (hp : p.Prime) (hlg : 1 ≤ Real.logb p (2 * L.sc.a)) {j : ℕ} (hj : j ∈ SizeData₂.lifts D) (t0 : HH D) :
    (∑ s ∈ topsOn X p t0, askP X a b p j s) +
      (∑ s ∈ (topsOn X p t0).filter (fun s => IsV X p s), Mn X a b p j s) -
      (Nv X p t0 : ℝ) * (3 * cG L * Real.logb p (2 * L.sc.a)) ≤ gU X K a b p j t0 + dl X K p t0 := by sorry
