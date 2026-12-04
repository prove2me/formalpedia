-- Prove2me | Theorems.hex_dd.hex_4b.Thm_Formalism_MainStatements_RankOne_quot_exists
-- name    : Formalism.MainStatements.RankOne.quot_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:29:08.900743+00:00
-- url     : https://prove2.me/theorems/dd4b77b1-024b-5c61-af94-2f818197a024
-- title:
--   Rank One: quot exists
-- statement:
--   The Rank One construction uses the quot exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/MatGroupOf.lean#L44-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/MatGroupOf.lean#L44-L88

import Definitions.hex_5b.hex_7d.Def_CompanionTheory_AutomorphicTheory_RankOneTori_RpowNegLe
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
import Definitions.hex_ff.hex_bc.Def_CompanionTheory_AutomorphicTheory_RankOneTori_MatGroupOf
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC Formalism.FourierDecayAlt
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne
variable {k r : ℕ}

theorem Formalism.MainStatements.RankOne.quot_exists {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hγ : γ ∈ UH (Hpk k r)) {μG μR : Measure (Mt k r)} (hG : IsHaarOn (UH (Hpk k r)) μG)
    (hR : IsHaarOn (RStab k r γ) μR) :
    ∃ νR, PI.BesselPeriodGGP.IsQuotMeas μG (μR.map (fun x => fun i j => (γ⁻¹ * Matrix.of x * γ) i j)) νR := by sorry
