-- Prove2me | Theorems.hex_e0.hex_ac.Thm_GlobalTheory_CapelliCoeffs_capDet_dualWeyl_domain
-- name    : GlobalTheory.CapelliCoeffs.capDet_dualWeyl_domain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:46:48.350895+00:00
-- url     : https://prove2.me/theorems/e0ac77d9-5beb-53d1-8ab3-9076e5e4c8cb
-- title:
--   Capelli Coeffs: cap Det dual Weyl domain
-- statement:
--   The Capelli Coeffs construction uses the cap Det dual Weyl domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliCoeffDualWeylEqCoeffProd.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliCoeffDualWeylEqCoeffProd.lean#L43-L61

import Mathlib
import Definitions.hex_6b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPol
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_e1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliCoeffDualWeylEqCoeffProd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame Formalism.CohomologicalDescent.LD GlobalTheory.CapelliLink
noncomputable section
open GlobalTheory GlobalTheory.CapelliCoeffs
open Polynomial

theorem GlobalTheory.CapelliCoeffs.capDet_dualWeyl_domain (O : Type) [CommRing O] [IsDomain O] [CharZero O] (N : ℕ) (ν : Fin N → ℕ)
    (hν : Antitone ν) (f : MvPolynomial (Fin N × Fin N) O) (hf : f ∈ Formalism.GradedWeylDivisibility.dualWeyl O N N ν) (u : ℤ) :
    Formalism.BranchingDeterminantCap.capDet (fun a b => Formalism.GradedWeylDivisibility.rowDivL O a b 1) u f =
      ((∏ j : Fin N, (u + ((j : ℕ) : ℤ) - (ν j : ℤ)) : ℤ) : O) • f := by sorry
