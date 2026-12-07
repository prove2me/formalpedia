-- Prove2me | Theorems.hex_e0.hex_fe.Thm_P2M_GlobalTheory_BKGal_CocycleInt_TWincl_smul__b3510e117c43
-- name    : P2M_GlobalTheory_BKGal_CocycleInt_TWincl_smul__b3510e117c43
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:27:33.323393+00:00
-- url     : https://prove2.me/theorems/e0fe04fe-0dad-5e9b-9e8c-a3c31df66970
-- title:
--   P2 M Global Theory BKGal Cocycle Int TWincl smul  b3510e117c43: P2 M Global Theory BKGal Cocycle Int TWincl smul  b3510e117c43
-- statement:
--   The P2 M Global Theory BKGal Cocycle Int TWincl smul  b3510e117c43 construction uses the P2 M Global Theory BKGal Cocycle Int TWincl smul  b3510e117c43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PotentialCocycleMemLPowLattice.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PotentialCocycleMemLPowLattice.lean#L25-L32

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_42.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowGaloisSubOneMemTensorAcrisImageStatement
import Definitions.hex_a7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MuPowSmulAcrisLatticeMemAcrisTensorStatement
import Definitions.hex_28.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MuPowSmulCrystallineValueMemAinfLatticeStatement
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MuPowSmulActBSubMemStatement
import Definitions.hex_c5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemLatticeOfAcrisBoundStatement
import Definitions.hex_b2.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialCocycleMemLPowLattice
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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.CocycleInt

theorem P2M_GlobalTheory_BKGal_CocycleInt_TWincl_smul__b3510e117c43 {O R R' G Qp LL : Type} [CommRing O] [CommRing R] [CommRing R'] [Algebra O R] [Algebra O R']
    [Group G] [TopologicalSpace G] [Field Qp] [Field LL] [Algebra Qp LL] [Algebra O LL] [TopologicalSpace LL]
    (f : R →ₐ[O] R') (T : LocLat G Qp LL O) (r : R) (z : TW R T) :
    TWincl f T (r • z) = f r • TWincl f T z := by sorry

alias «GlobalTheory».«BKGal».«CocycleInt».«TWincl_smul'» := P2M_GlobalTheory_BKGal_CocycleInt_TWincl_smul__b3510e117c43
