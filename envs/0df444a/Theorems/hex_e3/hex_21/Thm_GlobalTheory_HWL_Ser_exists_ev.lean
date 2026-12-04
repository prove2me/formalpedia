-- Prove2me | Theorems.hex_e3.hex_21.Thm_GlobalTheory_HWL_Ser_exists_ev
-- name    : GlobalTheory.HWL.Ser.exists_ev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:49:09.268793+00:00
-- url     : https://prove2.me/theorems/e3219664-ac1d-5f91-a530-5e2646dccc76
-- title:
--   Ser: exists ev
-- statement:
--   The Ser construction uses the exists ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneAddXMulDerivativeBinomial.lean#L158-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneAddXMulDerivativeBinomial.lean#L158-L179

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueEv
import Definitions.hex_2e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBinomial
import Theorems.hex_93.hex_9e.Thm_GlobalTheory_HWL_SeriesEval_exists_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Ser
open PowerSeries
variable {l : ℕ} [Fact l.Prime] {O L : Type} [CommRing O] [Field L] [CharZero L] [Algebra ℚ L] [Algebra ℤ_[l] O]
  [Algebra ℤ_[l] L] [Algebra O L] [IsScalarTower ℤ_[l] O L] {v : AddValuation L (WithTop ℚ)}
omit [Fact l.Prime] [CharZero L] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L] [IsScalarTower ℤ_[l] O L]

theorem GlobalTheory.HWL.Ser.exists_ev (H : EvLaw l (O := O) v inferInstance) : ∃ ev : L → (O⟦X⟧ →ₐ[O] L⟦X⟧),
    (∀ ζ, (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) → ev ζ X = C ζ * exp L - 1) ∧
    (∀ ζ, ¬ (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) → ev ζ = ev 1) ∧
    ∀ ζ, ∃ j : ℕ, (constantCoeff (ev ζ X) + 1) ^ l ^ j = 1 := by sorry
