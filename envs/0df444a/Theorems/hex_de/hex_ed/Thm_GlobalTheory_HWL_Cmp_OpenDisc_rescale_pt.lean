-- Prove2me | Theorems.hex_de.hex_ed.Thm_GlobalTheory_HWL_Cmp_OpenDisc_rescale_pt
-- name    : GlobalTheory.HWL.Cmp.OpenDisc.rescale_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:55:04.751487+00:00
-- url     : https://prove2.me/theorems/deedab12-5c8c-5ebf-9436-d5f1a0639a8d
-- title:
--   Open Disc: rescale pt
-- statement:
--   The Open Disc construction uses the rescale pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L149-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L149-L155

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.OpenDisc
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {n : ℕ}
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}

theorem GlobalTheory.HWL.Cmp.OpenDisc.rescale_pt (c ζ : ↥LL.1) : PowerSeries.rescale c (PowerSeries.C ζ * PowerSeries.exp ↥LL.1 - 1) =
    PowerSeries.C ζ * PowerSeries.rescale c (PowerSeries.exp ↥LL.1) - 1 := by sorry
