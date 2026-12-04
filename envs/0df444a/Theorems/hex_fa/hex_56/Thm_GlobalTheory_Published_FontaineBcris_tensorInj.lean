-- Prove2me | Theorems.hex_fa.hex_56.Thm_GlobalTheory_Published_FontaineBcris_tensorInj
-- name    : GlobalTheory.Published.FontaineBcris.tensorInj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:56:00.366154+00:00
-- url     : https://prove2.me/theorems/fa56ba38-6bf2-5d2b-8afc-b1efd6fe6b22
-- title:
--   Fontaine Bcris: tensor Inj
-- statement:
--   The Fontaine Bcris construction uses the tensor Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/OneSubPhiOntoOfFilZero.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/OneSubPhiOntoOfFilZero.lean#L26-L26

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_3f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisOneSubFrobeniusSurjective
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.FontaineBcris
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Published.FontaineBcris.tensorInj (h : FontaineBcris) (C : Core l) : C.TensorInj := by sorry
