-- Prove2me | Theorems.hex_fd.hex_2b.Thm_GlobalTheory_CompanionTheory_CapelliMap_map_Tm
-- name    : GlobalTheory.CompanionTheory.CapelliMap.map_Tm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:53:53.142234+00:00
-- url     : https://prove2.me/theorems/fd2bcea5-6ae3-5732-a8b3-5b459c9752a0
-- title:
--   Capelli Map: map Tm
-- statement:
--   The Capelli Map construction uses the map Tm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapQdetEtr.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapQdetEtr.lean#L11-L14

import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_bd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapQdetEtr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapelliMap
variable {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

theorem GlobalTheory.CompanionTheory.CapelliMap.map_Tm (φ : A →ₐ[ℂ] B) {n : ℕ} (X : Fin n → Fin n → A) (u : ℂ) (a b : Fin n) :
    φ (Formalism.REAL.Tm X u a b) = Formalism.REAL.Tm (fun a b => φ (X a b)) u a b := by sorry
