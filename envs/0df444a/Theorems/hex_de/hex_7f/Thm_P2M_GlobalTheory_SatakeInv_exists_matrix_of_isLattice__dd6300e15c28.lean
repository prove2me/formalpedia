-- Prove2me | Theorems.hex_de.hex_7f.Thm_P2M_GlobalTheory_SatakeInv_exists_matrix_of_isLattice__dd6300e15c28
-- name    : P2M_GlobalTheory_SatakeInv_exists_matrix_of_isLattice__dd6300e15c28
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:37.192065+00:00
-- url     : https://prove2.me/theorems/de7fbca3-84e9-5e59-9251-d95ecadea4b2
-- title:
--   P2 M Global Theory Satake Inv exists matrix of is Lattice  dd6300e15c28: P2 M Global Theory Satake Inv exists matrix of is Lattice  dd6300e15c28
-- statement:
--   The P2 M Global Theory Satake Inv exists matrix of is Lattice  dd6300e15c28 construction uses the P2 M Global Theory Satake Inv exists matrix of is Lattice  dd6300e15c28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L40-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L40-L73

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_e6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegralStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
import Definitions.hex_16.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open GlobalTheory.LatHecke GlobalTheory.RowSatakeBound Matrix

theorem P2M_GlobalTheory_SatakeInv_exists_matrix_of_isLattice__dd6300e15c28 {R K : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {n : ℕ} (M : Submodule R (Fin n → K)) [Submodule.IsLattice K M] :
    ∃ B : GL (Fin n) K, ∀ x : Fin n → K, x ∈ M ↔
      ∀ i, ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec x i ∈ (algebraMap R K).range := by sorry

alias «GlobalTheory».«SatakeInv».«exists_matrix_of_isLattice'» := P2M_GlobalTheory_SatakeInv_exists_matrix_of_isLattice__dd6300e15c28
