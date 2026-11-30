-- Prove2me | Theorems.hex_e6.hex_b9.Thm_PositivityTheory_PfBern_Assembly_range_ne_bot_ne_top
-- name    : PositivityTheory.PfBern.Assembly.range_ne_bot_ne_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:54:39.54353+00:00
-- url     : https://prove2.me/theorems/e6b94f5c-3191-5ec1-aedd-cdd61facba24
-- title:
--   Assembly: range ne bot ne top
-- statement:
--   The Assembly construction uses the range ne bot ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/Assembly.lean#L114-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/Assembly.lean#L114-L128

import Mathlib
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
import Definitions.hex_30.hex_be.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_TwKerLeComapOf
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Assembly
variable {G : Type} [Group G] {X D A B Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup Z] [Module ℂ Z]
variable [TopologicalSpace G]
omit [TopologicalSpace G]

theorem PositivityTheory.PfBern.Assembly.range_ne_bot_ne_top (DS : A →ₗ[ℂ] D) (DT : B →ₗ[ℂ] D) (Dp : D →ₗ[ℂ] B) (hinj : Function.Injective DS)
    [Nontrivial A] [Nontrivial B] (h0 : ∀ a, Dp (DS a) = 0) (h1 : ∀ b, Dp (DT b) = b) :
    LinearMap.range DS ≠ ⊥ ∧ LinearMap.range DS ≠ ⊤ := by sorry
