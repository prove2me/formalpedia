-- Prove2me | Theorems.hex_f8.hex_13.Thm_GlobalTheory_MemLoc_fits_inv
-- name    : GlobalTheory.MemLoc.fits_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:21:40.622952+00:00
-- url     : https://prove2.me/theorems/f81392b7-e6c7-54ab-a245-b7abee9d5cd3
-- title:
--   Mem Loc: fits inv
-- statement:
--   The Mem Loc construction uses the fits inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodRingCoreCrystallineDeRhamInvariants.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodRingCoreCrystallineDeRhamInvariants.lean#L44-L46

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.MemLoc
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.MemLoc.fits_inv : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (C : Core l), Fits T C → C.InvB ∧ C.InvdR := by sorry
