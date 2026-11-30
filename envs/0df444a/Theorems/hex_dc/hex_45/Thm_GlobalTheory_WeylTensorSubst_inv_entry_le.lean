-- Prove2me | Theorems.hex_dc.hex_45.Thm_GlobalTheory_WeylTensorSubst_inv_entry_le
-- name    : GlobalTheory.WeylTensorSubst.inv_entry_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:27:09.412392+00:00
-- url     : https://prove2.me/theorems/dc453b29-ec97-59ce-81da-adb33f44535b
-- title:
--   Weyl Tensor Subst: inv entry le
-- statement:
--   The Weyl Tensor Subst construction uses the inv entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylLatticeDualInvariantUnit.lean#L141-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylLatticeDualInvariantUnit.lean#L141-L152

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_49.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquare
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnit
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
open GlobalTheory GlobalTheory.WeylTensorSubst
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem GlobalTheory.WeylTensorSubst.inv_entry_le {g : Matrix (Fin N) (Fin N) ℂ_[p]} (hg : ∀ a b, ‖g a b‖ ≤ 1) (hd : ‖g.det‖ = 1) (a b : Fin N) :
    ‖g⁻¹ a b‖ ≤ 1 := by sorry
