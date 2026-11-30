-- Prove2me | Theorems.hex_de.hex_a3.Thm_GlobalTheory_CellDec_diagT_conj_mem
-- name    : GlobalTheory.CellDec.diagT_conj_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:39:24.215037+00:00
-- url     : https://prove2.me/theorems/dea3117d-52d3-4788-be85-d826802ee9d1
-- title:
--   Cell Dec: diag T conj mem
-- statement:
--   The Cell Dec construction uses the diag T conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicUnitriangularMulMemUnipotentTimesIntegral.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicUnitriangularMulMemUnipotentTimesIntegral.lean#L64-L73

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_4f.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LeviEmbMemNormalizerLower
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CellDec
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.CellDec.diagT_conj_mem {R : Type} [CommRing R] (w : Fin n → Rˣ) {u : GL (Fin n) R}
    (hu : u ∈ GlobalTheory.SmGL.unipB R (Fin n)) :
    GlobalTheory.SmGL.diagT R (Fin n) w * u * (GlobalTheory.SmGL.diagT R (Fin n) w)⁻¹ ∈ GlobalTheory.SmGL.unipB R (Fin n) := by sorry
