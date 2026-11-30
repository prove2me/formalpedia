-- Prove2me | Theorems.hex_dd.hex_8b.Thm_GlobalTheory_grauert_homology
-- name    : GlobalTheory.grauert_homology
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:06:51.152856+00:00
-- url     : https://prove2.me/theorems/dd8b6138-ec71-5111-9829-6146c41f6b97
-- title:
--   Global Theory: grauert homology
-- statement:
--   The Global Theory construction uses the grauert homology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L634-L658
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L634-L658

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

theorem GlobalTheory.grauert_homology [IsReduced R] (K : HomologicalComplex (ModuleCat.{v} R) c)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)] (i : ι)
    (h : IsLocallyConstant fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homology i)) :
    Module.Finite R (K.homology i) ∧ Module.Projective R (K.homology i) ∧
    ∀ (S : Type w) [CommRing S] (φ : R →+* S),
      ∃ e : (ModuleCat.extendScalars φ).obj (K.homology i) ≅
          (((ModuleCat.extendScalars φ).mapHomologicalComplex c).obj K).homology i,
        (ModuleCat.extendScalars φ).map (K.homologyπ i) ≫ e.hom =
          (((ModuleCat.extendScalars φ).mapHomologicalComplex c).obj K).liftCycles
            ((ModuleCat.extendScalars φ).map (K.iCycles i)) (c.next i) rfl
            (map_iCycles_d _ K i _) ≫
          (((ModuleCat.extendScalars φ).mapHomologicalComplex c).obj K).homologyπ i := by sorry
