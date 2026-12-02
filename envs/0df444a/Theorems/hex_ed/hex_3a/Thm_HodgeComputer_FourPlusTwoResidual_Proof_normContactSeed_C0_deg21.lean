-- Prove2me | Theorems.hex_ed.hex_3a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactSeed_C0_deg21
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_C0_deg21
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T15:55:47.71417+00:00
-- url     : https://prove2.me/theorems/ed3aa078-148e-5837-9a8f-4c0df17560a7
-- title:
--   HodgeComputer lemma: normContactSeed C0 deg21
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_C0_deg21` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactSeed.lean

import Definitions.hex_04.hex_08.Def_HodgeComputerFPT_NormContactSeed

open scoped BigOperators

theorem HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_C0_deg21 {K : Type*} [Field K] [CharZero K]
    (e : FptMonomials.Exp) (he : e 0 + e 1 + e 2 + e 3 = 21) :
    ∃ q : Fin 8 → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (21 - FptNormContactSeed.degs_C0 j)) ∧
      MvPolynomial.monomial e (1 : K) =
        ∑ j : Fin 8, q j * MvPolynomial.map (Int.castRingHom K) (FptNormContactSeed.gensZ_C0 j) := by
  sorry
