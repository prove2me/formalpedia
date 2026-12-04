-- Prove2me | Theorems.hex_ea.hex_0a.Thm_GlobalTheory_Proof_latticeNormalForm_modulo_unipotentSemidirect_latticeNormalForm
-- name    : GlobalTheory.Proof.latticeNormalForm_modulo_unipotentSemidirect.latticeNormalForm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:31:14.935626+00:00
-- url     : https://prove2.me/theorems/ea0a6180-adb6-514a-9f90-917243547f0a
-- title:
--   lattice Normal Form modulo unipotent Semidirect: lattice Normal Form
-- statement:
--   The lattice Normal Form modulo unipotent Semidirect construction uses the lattice Normal Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeNormalFormModuloUnipotentSemidirect.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeNormalFormModuloUnipotentSemidirect.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
import Definitions.hex_b5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormModuloUnipotentSemidirect
import Theorems.hex_1c.hex_a0.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_latticeNormalForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.latticeNormalForm_modulo_unipotentSemidirect

theorem GlobalTheory.Proof.latticeNormalForm_modulo_unipotentSemidirect.latticeNormalForm : GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect.LatticeNormalForm := by sorry
