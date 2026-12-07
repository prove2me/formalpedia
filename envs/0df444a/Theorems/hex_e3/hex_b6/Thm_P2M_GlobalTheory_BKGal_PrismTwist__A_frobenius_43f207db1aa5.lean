-- Prove2me | Theorems.hex_e3.hex_b6.Thm_P2M_GlobalTheory_BKGal_PrismTwist__A_frobenius_43f207db1aa5
-- name    : P2M_GlobalTheory_BKGal_PrismTwist__A_frobenius_43f207db1aa5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:02.87312+00:00
-- url     : https://prove2.me/theorems/e3b6d894-1d61-5ee3-9de7-397d263779e3
-- title:
--   P2 M Global Theory BKGal Prism Twist  A frobenius 43f207db1aa5: P2 M Global Theory BKGal Prism Twist  A frobenius 43f207db1aa5
-- statement:
--   The P2 M Global Theory BKGal Prism Twist  A frobenius 43f207db1aa5 construction uses the P2 M Global Theory BKGal Prism Twist  A frobenius 43f207db1aa5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPrismGaloisLiftIsPrismHom.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPrismGaloisLiftIsPrismHom.lean#L54-L59

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismGaloisLiftIsPrismHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.PrismTwist
variable {l : ℕ} [hl : Fact l.Prime] (a : ℕ) [NeZero a] {e : ℕ} [NeZero e] (ϖ : GlobalTheory.BKReal.PiSys l e)

theorem P2M_GlobalTheory_BKGal_PrismTwist__A_frobenius_43f207db1aa5 (g : GQ l) (x : Ainf l) :
    Per.σA g (WittVector.frobenius x) = WittVector.frobenius (Per.σA g x) := by sorry

alias «GlobalTheory».«BKGal».«PrismTwist».«σA_frobenius» := P2M_GlobalTheory_BKGal_PrismTwist__A_frobenius_43f207db1aa5
