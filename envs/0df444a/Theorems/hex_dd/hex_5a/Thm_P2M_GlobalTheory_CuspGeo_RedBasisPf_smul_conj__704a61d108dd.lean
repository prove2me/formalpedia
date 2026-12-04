-- Prove2me | Theorems.hex_dd.hex_5a.Thm_P2M_GlobalTheory_CuspGeo_RedBasisPf_smul_conj__704a61d108dd
-- name    : P2M_GlobalTheory_CuspGeo_RedBasisPf_smul_conj__704a61d108dd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:08:09.78028+00:00
-- url     : https://prove2.me/theorems/dd5a7e2c-25db-5d1d-af36-77b272d096c0
-- title:
--   P2 M Global Theory Cusp Geo Red Basis Pf smul conj  704a61d108dd: P2 M Global Theory Cusp Geo Red Basis Pf smul conj  704a61d108dd
-- statement:
--   The P2 M Global Theory Cusp Geo Red Basis Pf smul conj  704a61d108dd construction uses the P2 M Global Theory Cusp Geo Red Basis Pf smul conj  704a61d108dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsReducedBasisBoundedTypeOfInstance.lean#L135-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsReducedBasisBoundedTypeOfInstance.lean#L135-L137

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_29.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SiegelCover
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelSetEntryBoundOfLatticeMin
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReducedBasisIntegralConjEntriesBoundedStatement
import Definitions.hex_63.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelReducedIntegralFormBoundedEntriesStatement
import Definitions.hex_59.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspIntegralBasisCovolumeConstant
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulMatTranspose
import Definitions.hex_3d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceFormRealCoordinatesIntegralGramStatement
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReducedBasisBoundedTypeOfInstance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.RedBasisPf

theorem P2M_GlobalTheory_CuspGeo_RedBasisPf_smul_conj__704a61d108dd {N : ℕ} (l : ℝ) (A B : Matrix (Fin N) (Fin N) ℝ) :
    (l • A) * B * (l • A)ᵀ = (l * l) • (A * B * Aᵀ) := by sorry

alias «GlobalTheory».«CuspGeo».«RedBasisPf».«smul_conj'» := P2M_GlobalTheory_CuspGeo_RedBasisPf_smul_conj__704a61d108dd
