-- Prove2me | Theorems.hex_e5.hex_55.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_surj
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.EigB.surj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:55:02.826308+00:00
-- url     : https://prove2.me/theorems/e5559dfd-ce4f-5c6f-b657-e599e57bae05
-- title:
--   Eig B: surj
-- statement:
--   The Eig B construction uses the surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L348-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L348-L461

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.EigB.surj {r : ℕ} (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (P : HeightOneSpectrum (𝓞 E))
    (ε : Fin r → S.V) (hε : ∀ a, ε a ∈ Λ)
    (hnk : ∀ c : Fin r → 𝓞 E, (∀ l ∈ Λ, ∃ p ∈ P.asIdeal, algebraMap (𝓞 E) E p =
      ∑ a, algebraMap (𝓞 E) E (c a) * S.hT (ε a) l) → ∀ a, c a ∈ P.asIdeal) :
    ∃ t : 𝓞 E, t ∉ P.asIdeal ∧ ∀ u : Fin r → 𝓞 E, ∃ l ∈ Λ, ∀ a,
      S.hT (ε a) l = algebraMap (𝓞 E) E t * algebraMap (𝓞 E) E (u a) := by sorry
