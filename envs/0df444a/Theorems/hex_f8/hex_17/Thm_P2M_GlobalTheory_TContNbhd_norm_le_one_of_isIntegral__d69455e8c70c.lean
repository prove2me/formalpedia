-- Prove2me | Theorems.hex_f8.hex_17.Thm_P2M_GlobalTheory_TContNbhd_norm_le_one_of_isIntegral__d69455e8c70c
-- name    : P2M_GlobalTheory_TContNbhd_norm_le_one_of_isIntegral__d69455e8c70c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:42.372757+00:00
-- url     : https://prove2.me/theorems/f817bc92-7341-513a-905f-443fcbce940b
-- title:
--   P2 M Global Theory TCont Nbhd norm le one of is Integral  d69455e8c70c: P2 M Global Theory TCont Nbhd norm le one of is Integral  d69455e8c70c
-- statement:
--   The P2 M Global Theory TCont Nbhd norm le one of is Integral  d69455e8c70c construction uses the P2 M Global Theory TCont Nbhd norm le one of is Integral  d69455e8c70c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisLatticePrimePowSmulTendstoZero.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisLatticePrimePowSmulTendstoZero.lean#L12-L22

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisLatticePrimePowSmulTendstoZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.TContNbhd

theorem P2M_GlobalTheory_TContNbhd_norm_le_one_of_isIntegral__d69455e8c70c {R C : Type} [CommRing R] [NormedField C] [IsUltrametricDist C]
    [Algebra R C] (hR : ∀ r : R, ‖algebraMap R C r‖ ≤ 1) {x : C} (hx : IsIntegral R x) : ‖x‖ ≤ 1 := by sorry

alias «GlobalTheory».«TContNbhd».«norm_le_one_of_isIntegral'» := P2M_GlobalTheory_TContNbhd_norm_le_one_of_isIntegral__d69455e8c70c
