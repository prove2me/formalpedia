-- Prove2me | Theorems.hex_f7.hex_8d.Thm_MassDataMassesW_prjF_val
-- name    : MassDataMassesW.prjF_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:56:04.004127+00:00
-- url     : https://prove2.me/theorems/f78d85b8-7ab1-5187-aa4d-56203521ac01
-- title:
--   Mass Data Masses W: prj F val
-- statement:
--   The Mass Data Masses W construction uses the prj F val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MeasurePrjFPreimage.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MeasurePrjFPreimage.lean#L22-L23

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

theorem MassDataMassesW.prjF_val (g : Hsub (AF F) σ J P) :
    ((prjF σ J P g : Hsub (Af F) σ J P) : HA (Af F) σ J) = (splitA σ J (g : HA (AF F) σ J)).2 := by sorry
