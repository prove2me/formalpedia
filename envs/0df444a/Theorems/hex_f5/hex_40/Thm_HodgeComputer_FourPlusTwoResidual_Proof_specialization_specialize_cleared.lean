-- Prove2me | Theorems.hex_f5.hex_40.Thm_HodgeComputer_FourPlusTwoResidual_Proof_specialization_specialize_cleared
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.specialization_specialize_cleared
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:04:29.424655+00:00
-- url     : https://prove2.me/theorems/f540d3a9-0d3e-5e97-aaeb-be29dfc97c5b
-- title:
--   ## Part 2: Clearing a rational core solution & unconditional specialization to `H_0` -/
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.specialization_specialize_cleared` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptSpecialization.lean

import Definitions.hex_8b.hex_ec.Def_HodgeComputerFPT_Suspension
import Definitions.hex_68.hex_80.Def_HodgeComputerFormal_Algebra

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.specialization_specialize_cleared {E : Type u} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (t0 : E → ℂ) (H0 A : FptSuspension.CorePoly)
    (hH0_eq : MvPolynomial.map (MvPolynomial.eval t0) H_param = H0)
    (hH0_ne : H0 ≠ 0)
    (G : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (M : Fin 4 → MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (hG_ne : G ≠ 0)
    (hPDE : 3 * H_param * (G * HodgeTestbed.divergence M - HodgeTestbed.directional G M) -
            5 * G * HodgeTestbed.directional H_param M =
            3 * H_param * G ^ 2 * MvPolynomial.map MvPolynomial.C A) :
    ∃ (G0 : FptSuspension.CorePoly) (M0 : Fin 4 → FptSuspension.CorePoly), G0 ≠ 0 ∧
      3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
        5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A := by
  sorry
