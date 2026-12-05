-- Prove2me | Theorems.hex_f3.hex_84.Thm_GlobalTheory_WeylLatDualProof_mainProof
-- name    : GlobalTheory.WeylLatDualProof.mainProof
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:53:55.498687+00:00
-- url     : https://prove2.me/theorems/f3842c05-31a9-5c31-8b71-bf0683408a91
-- title:
--   Weyl Lat Dual Proof: main Proof
-- statement:
--   The Weyl Lat Dual Proof construction uses the main Proof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MainProof.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MainProof.lean#L15-L29

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Definitions.hex_7f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnMinorProductsFockReproducingIdentityStatement
import Definitions.hex_e8.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualBasesColProdStatement
import Definitions.hex_62.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMinorsIffBasisStatement
import Definitions.hex_ca.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDeXExpandStatement
import Definitions.hex_8b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombMemIffStatement
import Definitions.hex_ce.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MainProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylLatDualProof

theorem GlobalTheory.WeylLatDualProof.mainProof : WeylLatticeDuality.Stmt := by sorry
