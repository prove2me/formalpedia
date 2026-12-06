-- Prove2me | Theorems.hex_e5.hex_77.Thm_P2M_GlobalTheory_BSP_BK____pos_lt_one_galPer_8af5e841a6da
-- name    : P2M_GlobalTheory_BSP_BK____pos_lt_one_galPer_8af5e841a6da
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:56:24.059859+00:00
-- url     : https://prove2.me/theorems/e5774827-3c42-5503-9cdd-ba5ffc84a5fb
-- title:
--   P2 M Global Theory BSP BK    pos lt one gal Per 8af5e841a6da: P2 M Global Theory BSP BK    pos lt one gal Per 8af5e841a6da
-- statement:
--   The P2 M Global Theory BSP BK    pos lt one gal Per 8af5e841a6da construction uses the P2 M Global Theory BSP BK    pos lt one gal Per 8af5e841a6da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineDiscPeriodsGaloisActionEq.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineDiscPeriodsGaloisActionEq.lean#L103-L107

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinAinfDiscIsDomainNormBoundsStatement
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasisStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodsGaloisActionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
open GlobalTheory.BSP.BK
variable (bk : BK K)

theorem P2M_GlobalTheory_BSP_BK____pos_lt_one_galPer_8af5e841a6da : 0 < bk.ρ₀ ∧ bk.ρ₀ < 1 := by sorry

alias «GlobalTheory».«BSP».«BK».«ρ₀_pos_lt_one_galPer» := P2M_GlobalTheory_BSP_BK____pos_lt_one_galPer_8af5e841a6da
