-- Prove2me | Theorems.hex_fb.hex_ef.Thm_GlobalTheory_CompanionTheory_DiscreteSeries_isDS_sk_imp_upqRep
-- name    : GlobalTheory.CompanionTheory.DiscreteSeries.isDS_sk_imp_upqRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:55:24.497238+00:00
-- url     : https://prove2.me/theorems/fbefba3f-9000-56ae-92e7-8bb4338f95e0
-- title:
--   Discrete Series: is DS sk imp upq Rep
-- statement:
--   The Discrete Series construction uses the is DS sk imp upq Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsDSSkImpUpqRep.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsDSSkImpUpqRep.lean#L9-L13

import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_3e.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsDSSkImpUpqRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiscreteSeries

theorem GlobalTheory.CompanionTheory.DiscreteSeries.isDS_sk_imp_upqRep (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) :
    Formalism.MainNotions.S.IsDS ε lam σ → PI.UpqRep.IsDS ε lam σ := by sorry
