-- Prove2me | Theorems.hex_e6.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_curve_71725672109e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_curve_71725672109e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:33.937336+00:00
-- url     : https://prove2.me/theorems/e62e52d7-4517-5bbf-aa5e-4f57ff598cfb
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At curve 71725672109e: P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At curve 71725672109e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At curve 71725672109e construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At curve 71725672109e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L36-L44

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_ee.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutator
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Bracket
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_curve_71725672109e (z : Fin n → Fin n → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => (Matrix.of.symm (Matrix.of z * NormedSpace.exp (t • X)) : Fin n → Fin n → ℂ))
      (rightMul X z) 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Bracket».«hasDerivAt_curve» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_curve_71725672109e
