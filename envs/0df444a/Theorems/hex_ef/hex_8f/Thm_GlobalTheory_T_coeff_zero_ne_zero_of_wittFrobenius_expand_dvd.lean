-- Prove2me | Theorems.hex_ef.hex_8f.Thm_GlobalTheory_T_coeff_zero_ne_zero_of_wittFrobenius_expand_dvd
-- name    : GlobalTheory.T.coeff_zero_ne_zero_of_wittFrobenius_expand_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:33.72119+00:00
-- url     : https://prove2.me/theorems/ef8f713d-6f9a-5486-b57c-473b51ae08d9
-- title:
--   T: coeff zero ne zero of witt Frobenius expand dvd
-- statement:
--   The T construction uses the coeff zero ne zero of witt Frobenius expand dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroNeZeroOfWittFrobeniusExpandDvdStatement.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroNeZeroOfWittFrobeniusExpandDvdStatement.lean#L13-L15

import Mathlib
import Definitions.hex_d4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroNeZeroOfWittFrobeniusExpandDvd
import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_23.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroNeZeroOfWittFrobeniusExpandDvdStatement
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_zero_ne_zero_of_wittFrobenius_expand_dvd : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (P E : Polynomial (Wq l a)) (M : ℕ), P.Monic → E.coeff 0 ≠ 0 →
    Polynomial.expand (Wq l a) l (P.map (sigma l a : Wq l a →+* Wq l a)) ∣ E ^ M * P → P.coeff 0 ≠ 0 := by sorry
