-- Prove2me | Theorems.hex_f2.hex_4e.Thm_PI_OrbBoundFW_dl_off
-- name    : PI.OrbBoundFW.dl_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:24:19.019058+00:00
-- url     : https://prove2.me/theorems/f24ef8aa-250c-5503-94bd-3e600025bba9
-- title:
--   Orb Bound FW: dl off
-- statement:
--   The Orb Bound FW construction uses the dl off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/HidaSetting.lean#L67-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/HidaSetting.lean#L67-L83

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_9b.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting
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
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}

theorem PI.OrbBoundFW.dl_off {E : Ent D} {p : ℕ} [Fact p.Prime] (h : OrbOK D p) (u : D.what₂.Word) (i : ℕ) (z : Pl D)
    (Th : MvPowerSeries (ZMod (nP D p) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[p])
    (s : ZMod (nP D p)) (hs : s ∉ (orbLoc E p h u i z Th).TT) :
    ((orbLoc E p h u i z Th).Dl s : ℝ) = ((D.R.k : ℝ) - 1) * wOrb D p i z s + eOrb E p u i z s := by sorry
