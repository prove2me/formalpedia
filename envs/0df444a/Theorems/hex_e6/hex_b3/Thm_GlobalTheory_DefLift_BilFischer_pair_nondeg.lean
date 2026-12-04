-- Prove2me | Theorems.hex_e6.hex_b3.Thm_GlobalTheory_DefLift_BilFischer_pair_nondeg
-- name    : GlobalTheory.DefLift.BilFischer.pair_nondeg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:21:50.626463+00:00
-- url     : https://prove2.me/theorems/e6b3d0c9-04fd-5848-a865-5c85637b0a7c
-- title:
--   Bil Fischer: pair nondeg
-- statement:
--   The Bil Fischer construction uses the pair nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBilinearFischerPairingMatrixEntryPolynomia.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBilinearFischerPairingMatrixEntryPolynomia.lean#L109-L113

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_60.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.BilFischer
variable {σ : Type} [Fintype σ]

theorem GlobalTheory.DefLift.BilFischer.pair_nondeg (Q : MvPolynomial σ ℂ) (h : ∀ P, pair P Q = 0) : Q = 0 := by sorry
