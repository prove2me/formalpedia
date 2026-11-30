-- Prove2me | Theorems.hex_e2.hex_07.Thm_MassDataVolumesW_covol_eq_covolBy_w
-- name    : MassDataVolumesW.covol_eq_covolBy_w
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:39.130772+00:00
-- url     : https://prove2.me/theorems/e2071459-70e9-573a-bf6b-6686f469c1e4
-- title:
--   Mass Data Volumes W: covol eq covol By w
-- statement:
--   The Mass Data Volumes W construction uses the covol eq covol By w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovolumeFrames/InVolumesAtOfSWW.lean#L23-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovolumeFrames/InVolumesAtOfSWW.lean#L23-L49

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_46.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcWeil
import Definitions.hex_f1.hex_52.Def_Formalism_PeriodIntegrals_VolFromSW
import Definitions.hex_c8.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_Assembly
import Definitions.hex_70.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepSize
import Definitions.hex_76.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepFrameStd
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_4d.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_InVolumesAtOfSWW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataVolumesW
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Volumes
  Formalism.L2.SG.Measures Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {M : ℕ}
  {J : Matrix (Fin M) (Fin M) E}

theorem MassDataVolumesW.covol_eq_covolBy_w (hV : Formalism.L2.SG.Pf.NcWeil.VolStabW F E σ M J) (hJ : IsHermND σ J) {a : ℕ}
    (ha : 1 ≤ a) (haM : 2 * a < M) (X0 : Fin a → Fin M → E)
    (hT : ∀ i j, σ (gramE σ J X0 j i) = gramE σ J X0 i j)
    (hdet : (gramE σ J X0).det ≠ 0) {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ)
    {μ : Measure (HA (AF F) σ J)} (hμ : IsHaarH F E σ M J μ)
    {νX : Measure (Fin a → Fin M → AF F ⊗[F] E)} (hν : IsOmT F E σ M J ψ (gramE σ J X0) hT νX)
    {μ' : Measure (stabT (AF F) σ J X0)} (hμ' : μ'.IsHaarMeasure)
    (hc : IsCompatT F E σ M J X0 μ μ' νX) :
    covol μ' = covolBy (G := HA (AF F) σ J) (HFinIn (AF F) σ J) μ := by sorry
