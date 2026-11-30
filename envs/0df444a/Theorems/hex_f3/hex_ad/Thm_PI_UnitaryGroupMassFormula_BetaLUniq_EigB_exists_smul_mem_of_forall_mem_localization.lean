-- Prove2me | Theorems.hex_f3.hex_ad.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_exists_smul_mem_of_forall_mem_localization
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.EigB.exists_smul_mem_of_forall_mem_localization
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:33:46.071574+00:00
-- url     : https://prove2.me/theorems/f3adcaee-b962-52f2-8a8a-be5aa7ed1945
-- title:
--   Eig B: exists smul mem of forall mem localization
-- statement:
--   The Eig B construction uses the exists smul mem of forall mem localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L72-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L72-L81

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module (𝓞 E) W]

theorem PI.UnitaryGroupMassFormula.BetaLUniq.EigB.exists_smul_mem_of_forall_mem_localization (p : Ideal (𝓞 E)) [hp : p.IsPrime] (M : Submodule (𝓞 E) W) {n : ℕ} (x : Fin n → W)
    (hx : ∀ a, x a ∈ Formalism.HermitianLatticesTheory.localization₂ p M) : ∃ s : 𝓞 E, s ∉ p ∧ ∀ a, s • x a ∈ M := by sorry
