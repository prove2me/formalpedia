-- Prove2me | Theorems.hex_ee.hex_05.Thm_P2M_GlobalTheory_CrisComparison_inclL_smul__9ca9405db7e5
-- name    : P2M_GlobalTheory_CrisComparison_inclL_smul__9ca9405db7e5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:40:46.062955+00:00
-- url     : https://prove2.me/theorems/ee058c2f-28fb-5bdf-a402-e7ddd0150232
-- title:
--   P2 M Global Theory Cris Comparison incl L smul  9ca9405db7e5: P2 M Global Theory Cris Comparison incl L smul  9ca9405db7e5
-- statement:
--   The P2 M Global Theory Cris Comparison incl L smul  9ca9405db7e5 construction uses the P2 M Global Theory Cris Comparison incl L smul  9ca9405db7e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinBcrisComparisonFrobeniusNaturality.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinBcrisComparisonFrobeniusNaturality.lean#L40-L45

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_e6.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmpSemilinearPairStatement
import Definitions.hex_0f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitToBFrobEisStatement
import Definitions.hex_3c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiWInclLEPowStatement
import Definitions.hex_c5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToBcrisPhiStatement
import Definitions.hex_fd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisComparisonKisinLatticeStatement
import Definitions.hex_69.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBcrisComparisonFrobeniusNaturality
import Theorems.hex_2b.hex_4c.Thm_P2M_GlobalTheory_BKGal_CrisCmpExist_inclL_smul__01a26a1a7e63

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrisComparison

theorem P2M_GlobalTheory_CrisComparison_inclL_smul__9ca9405db7e5 {l : ℕ} [Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
    [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
    (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) {ι : Type} [Fintype ι] [DecidableEq ι] (P : PhiMod O K l e a ι)
    (r : OA l O) (c : ι → OA l O) : inclL t ϖ P (r • c) = inclO l O r • inclL t ϖ P c := by sorry

alias «GlobalTheory».«CrisComparison».«inclL_smul'» := P2M_GlobalTheory_CrisComparison_inclL_smul__9ca9405db7e5
