-- Prove2me | Theorems.hex_eb.hex_a1.Thm_PI_OrbBoundFW_prvF_of_orbitLetterBounds
-- name    : PI.OrbBoundFW.prvF_of_orbitLetterBounds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:01.332375+00:00
-- url     : https://prove2.me/theorems/eba1c16f-e68d-5c2e-9aab-1a79f3a058c3
-- title:
--   Orb Bound FW: prv F of orbit Letter Bounds
-- statement:
--   The Orb Bound FW construction uses the prv F of orbit Letter Bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/PrvFOfOrbitLetterBounds.lean#L17-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/PrvFOfOrbitLetterBounds.lean#L17-L59

import Definitions.hex_9b.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting
import Definitions.hex_32.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_AdmissibleOfJetBounds
import Definitions.hex_7d.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_LossLe
import Definitions.hex_d6.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SumWcLe
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Definitions.hex_49.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_PrvFOfOrbitLetterBounds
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

theorem PI.OrbBoundFW.prvF_of_orbitLetterBounds : ∀ (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (ce : ErrC) (E : Ent D) (C6 C : ℝ),
    OrbitLetterBoundsAll C6 C → Shape D L X E → CLarge C6 C K ce → OrbitValuationBound E X K ce := by sorry
