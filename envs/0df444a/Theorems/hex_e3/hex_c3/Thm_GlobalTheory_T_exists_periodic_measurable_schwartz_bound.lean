-- Prove2me | Theorems.hex_e3.hex_c3.Thm_GlobalTheory_T_exists_periodic_measurable_schwartz_bound
-- name    : GlobalTheory.T.exists_periodic_measurable_schwartz_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:15:48.402072+00:00
-- url     : https://prove2.me/theorems/e3c33616-a36e-5146-a15d-fde648bd10a4
-- title:
--   T: exists periodic measurable schwartz bound
-- statement:
--   The T construction uses the exists periodic measurable schwartz bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodicMeasurableSchwartzBoundStatement.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodicMeasurableSchwartzBoundStatement.lean#L24-L32

import Mathlib
import Definitions.hex_e8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodicMeasurableSchwartzBound
import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_56.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodingerStatement
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_20.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodPlaceTranslateCombinationLatticeIndica
import Definitions.hex_97.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlaceStatement
import Definitions.hex_cf.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ContinuousAtPlace
import Definitions.hex_46.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodicMeasurableSchwartzBoundStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open ValuativeRel
open scoped GlobalTheory.VacAny
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_periodic_measurable_schwartz_bound : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F),
    ∃ (r : (κ → AF F) → ℂ) (K : Set (κ → Fv F v)), @Measurable _ _ (borel _) _ r ∧
      (∀ x z, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At (evFin F v) z → r (x + z) = r x) ∧
      (∀ φ ∈ GlobalTheory.WeilM.SB (κ → Fv F v), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.tens (evFin F v) φ r ∈ GlobalTheory.WeilM.schA F κ) ∧
      IsCompact K ∧ (interior K).Nonempty ∧
      ∀ μA : @MeasureTheory.Measure (κ → AF F) (borel _), @MeasureTheory.Measure.IsAddHaarMeasure _ _ _ (borel _) μA →
        ∫⁻ x, K.indicator 1 (fun i => evFin F v (x i)) * ‖r x‖ₑ ^ 2 ∂μA ≠ 0 ∧
        ∫⁻ x, K.indicator 1 (fun i => evFin F v (x i)) * ‖r x‖ₑ ^ 2 ∂μA ≠ ⊤ := by sorry
