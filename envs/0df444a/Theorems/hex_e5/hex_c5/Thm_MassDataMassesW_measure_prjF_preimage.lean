-- Prove2me | Theorems.hex_e5.hex_c5.Thm_MassDataMassesW_measure_prjF_preimage
-- name    : MassDataMassesW.measure_prjF_preimage
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:00:22.260371+00:00
-- url     : https://prove2.me/theorems/e5c53000-ac09-4d4d-9ac8-bb89cf233b4f
-- title:
--   Mass Data Masses W: measure prj F preimage
-- statement:
--   The Mass Data Masses W construction uses the measure prj F preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MeasurePrjFPreimage.lean#L188-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MeasurePrjFPreimage.lean#L188-L220

import Mathlib
import Definitions.hex_d6.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_BcTensMapInclR
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Set
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal Pointwise Matrix
open MassDataMassesW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r)
variable [FiniteDimensional F E]

theorem MassDataMassesW.measure_prjF_preimage (M : MeasW σ J P) (hM : M.IsTextNorm) (S : Set (Hsub (Af F) σ J P))
    (hS : MeasurableSet S) : M.μH (prjF σ J P ⁻¹' S) = M.μHinf univ * M.μHf S := by sorry
