-- Prove2me | Theorems.hex_e0.hex_a9.Thm_GlobalTheory_SobolevBound_prod_ofFn_single
-- name    : GlobalTheory.SobolevBound.prod_ofFn_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:28:34.463221+00:00
-- url     : https://prove2.me/theorems/e0a9cce3-a218-570e-bc3f-3a59961811ed
-- title:
--   Sobolev Bound: prod of Fn single
-- statement:
--   The Sobolev Bound construction uses the prod of Fn single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingReindex.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingReindex.lean#L16-L27

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralProductExpChartAllRealPlacesLeStatement
import Definitions.hex_1e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousRepresentativePropertiesStatement
import Definitions.hex_8f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTranslateLeMultiplicityFundamentalStatement
import Definitions.hex_a6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingReindex
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.SobolevBound

theorem GlobalTheory.SobolevBound.prod_ofFn_single {M : Type*} [Monoid M] : ∀ {m : ℕ} (g : Fin m → M) (a : Fin m),
    (∀ i, i ≠ a → g i = 1) → (List.ofFn g).prod = g a
  := by sorry
