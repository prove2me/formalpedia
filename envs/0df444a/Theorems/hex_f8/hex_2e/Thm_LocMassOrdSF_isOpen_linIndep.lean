-- Prove2me | Theorems.hex_f8.hex_2e.Thm_LocMassOrdSF_isOpen_linIndep
-- name    : LocMassOrdSF.isOpen_linIndep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:51:54.198239+00:00
-- url     : https://prove2.me/theorems/f82e1d45-343a-5fc3-b018-0567c4e37015
-- title:
--   Loc Mass Ord SF: is Open lin Indep
-- statement:
--   The Loc Mass Ord SF construction uses the is Open lin Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/SelfDualMeasureSFinite.lean#L192-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/SelfDualMeasureSFinite.lean#L192-L208

import Definitions.hex_f5.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_Development
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSF
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
variable [FiniteDimensional F E] (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R]
  [IsTopologicalRing R]
attribute [local instance] isModTop_tens isTopRing_tens
include b

theorem LocMassOrdSF.isOpen_linIndep (hU : IsOpen {r : R | IsUnit r}) (hL : LIP R) {a M : ℕ} :
    IsOpen {X : Fin a → Fin M → R ⊗[F] E | LinearIndependent (R ⊗[F] E) X} := by sorry
