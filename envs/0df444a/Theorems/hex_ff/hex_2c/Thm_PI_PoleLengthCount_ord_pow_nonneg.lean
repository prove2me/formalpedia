-- Prove2me | Theorems.hex_ff.hex_2c.Thm_PI_PoleLengthCount_ord_pow_nonneg
-- name    : PI.PoleLengthCount.ord_pow_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:54:49.291134+00:00
-- url     : https://prove2.me/theorems/ff2cfb73-9d66-54db-9f76-9de0e611209b
-- title:
--   Pole Length Count: ord pow nonneg
-- statement:
--   The Pole Length Count construction uses the ord pow nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/LiftMul.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/LiftMul.lean#L49-L54

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
variable {Q}

theorem PI.PoleLengthCount.ord_pow_nonneg (hC : Q.InCurve) (ζ : PtsG G la) {x : OsK X la G.w} (hx : 0 ≤ ord (unifO X la G.N) ζ x)
    (n : ℕ) : 0 ≤ ord (unifO X la G.N) ζ (x ^ n) := by sorry
