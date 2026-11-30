-- Prove2me | Theorems.hex_e8.hex_24.Thm_PoleLengthBounds_mem_Jid_smul_top_of_JHfr
-- name    : PoleLengthBounds.mem_Jid_smul_top_of_JHfr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:07:11.877289+00:00
-- url     : https://prove2.me/theorems/e8240ec5-1314-5b93-b16b-1eae29d998b0
-- title:
--   Pole Length Bounds: mem Jid smul top of JHfr
-- statement:
--   The Pole Length Bounds construction uses the mem Jid smul top of JHfr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/HasseVan.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/HasseVan.lean#L12-L18

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_84.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseVan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds

theorem PoleLengthBounds.mem_Jid_smul_top_of_JHfr {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
    (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (u : WeightFamilies.Wt D j)
    {b : ℕ} (hb : 1 ≤ b) (y : ↥(HK X la w u)) (hy : (y : Lw X la w) ∈ JHfr X la w u b) :
    y ∈ Jid X la w • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)) := by sorry
