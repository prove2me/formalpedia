-- Prove2me | Theorems.hex_e1.hex_e4.Thm_GlobalTheory_SatLattice_sat_pow
-- name    : GlobalTheory.SatLattice.sat_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:12:02.987973+00:00
-- url     : https://prove2.me/theorems/e1e4d847-805b-5c08-b2f4-7d27d962bcdd
-- title:
--   Sat Lattice: sat pow
-- statement:
--   The Sat Lattice construction uses the sat pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralWittLatticeBasis.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralWittLatticeBasis.lean#L39-L47

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorizationStatement
import Definitions.hex_9c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralWittLatticeBasis
import Theorems.hex_02.hex_5f.Thm_GlobalTheory_MemLoc_XiSat_sat_pow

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
open GlobalTheory GlobalTheory.SatLattice
variable {R : Type} [CommRing R] [IsDomain R] {π : R} (O : Subring R)

theorem GlobalTheory.SatLattice.sat_pow (hπ : π ≠ 0) (h1 : ∀ w ∈ O, π ∣ w → ∃ v ∈ O, w = π * v) (n : ℕ) (x : R)
    (hx : π ^ n * x ∈ O) : x ∈ O := by sorry
