-- Prove2me | Theorems.hex_f0.hex_57.Thm_GlobalTheory_CuspRep_CuspidalL2GL_mem_cuspCont
-- name    : GlobalTheory.CuspRep.CuspidalL2GL.mem_cuspCont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:30.979158+00:00
-- url     : https://prove2.me/theorems/f05729ad-fe52-5c78-899a-c3c271c54861
-- title:
--   Cuspidal L2 GL: mem cusp Cont
-- statement:
--   The Cuspidal L2 GL construction uses the mem cusp Cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceAdelicGeneralLinearGroupNumberField.lean#L195-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceAdelicGeneralLinearGroupNumberField.lean#L195-L196

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.OpTrace GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {φ ψ : GA E a → ℂ}

theorem GlobalTheory.CuspRep.CuspidalL2GL.mem_cuspCont : φ ∈ cuspCont E a ↔ Continuous φ ∧ (∀ γ g, φ (ratGL E a γ * g) = φ g) ∧
    (∀ t g, φ (splitCentre E a t * g) = φ g) ∧ IsCuspidal φ := by sorry
