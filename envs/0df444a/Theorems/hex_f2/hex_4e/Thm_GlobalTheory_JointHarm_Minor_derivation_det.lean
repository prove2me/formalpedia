-- Prove2me | Theorems.hex_f2.hex_4e.Thm_GlobalTheory_JointHarm_Minor_derivation_det
-- name    : GlobalTheory.JointHarm.Minor.derivation_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:09:16.352073+00:00
-- url     : https://prove2.me/theorems/f24e5f4b-9487-5791-a156-cb4f58bace4c
-- title:
--   Minor: derivation det
-- statement:
--   The Minor construction uses the derivation det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L28-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L28-L48

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor

theorem GlobalTheory.JointHarm.Minor.derivation_det {A n : Type*} [CommRing A] [Algebra ℂ A] [DecidableEq n] [Fintype n]
    (D : Derivation ℂ A A) (M : Matrix n n A) :
    D M.det = ∑ i, (M.updateRow i fun j => D (M i j)).det := by sorry
