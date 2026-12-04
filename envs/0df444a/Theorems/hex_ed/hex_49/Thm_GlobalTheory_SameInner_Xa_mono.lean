-- Prove2me | Theorems.hex_ed.hex_49.Thm_GlobalTheory_SameInner_Xa_mono
-- name    : GlobalTheory.SameInner.Xa_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:22:55.89844+00:00
-- url     : https://prove2.me/theorems/ed49189a-60ae-5ac3-b816-97a6b1b40a9d
-- title:
--   Same Inner: Xa mono
-- statement:
--   The Same Inner construction uses the Xa mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticesSameInnerDifferByRationalUnipotent.lean#L364-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticesSameInnerDifferByRationalUnipotent.lean#L364-L365

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SameInner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E} (F0 : FlagG S r T)

theorem GlobalTheory.SameInner.Xa_mono {j k : ℕ} (h : j ≤ k) : F0.Xa j ≤ F0.Xa k := by sorry
