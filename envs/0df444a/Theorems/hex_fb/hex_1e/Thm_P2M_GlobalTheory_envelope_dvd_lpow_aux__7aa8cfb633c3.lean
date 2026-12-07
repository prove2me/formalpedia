-- Prove2me | Theorems.hex_fb.hex_1e.Thm_P2M_GlobalTheory_envelope_dvd_lpow_aux__7aa8cfb633c3
-- name    : P2M_GlobalTheory_envelope_dvd_lpow_aux__7aa8cfb633c3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:46:20.093485+00:00
-- url     : https://prove2.me/theorems/fb1ea76c-8b3b-518b-9f1c-46a4071f2e47
-- title:
--   P2 M Global Theory envelope dvd lpow aux  7aa8cfb633c3: P2 M Global Theory envelope dvd lpow aux  7aa8cfb633c3
-- statement:
--   The P2 M Global Theory envelope dvd lpow aux  7aa8cfb633c3 construction uses the P2 M Global Theory envelope dvd lpow aux  7aa8cfb633c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopeFrobeniusSolutionsPowDvd.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopeFrobeniusSolutionsPowDvd.lean#L22-L25

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdLOfGaloisSectionsBreuilKisinCoproductStatement
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopBasisDiscRegularStatement
import Definitions.hex_ac.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopeFrobeniusSolutionsPowDvd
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
open GlobalTheory

theorem P2M_GlobalTheory_envelope_dvd_lpow_aux__7aa8cfb633c3 {R : Type} [CommRing R] (L x y : R) (k : ℕ) (hxy : x = L * y) (h : L ^ k ∣ y) :
    L ^ (k + 1) ∣ x := by sorry

alias «GlobalTheory».«envelope_dvd_lpow_aux₄» := P2M_GlobalTheory_envelope_dvd_lpow_aux__7aa8cfb633c3
