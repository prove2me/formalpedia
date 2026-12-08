-- Prove2me | Theorems.hex_fa.hex_1e.Thm_ConstOverheadCompile_Main_Supplement_prepare_taylor_heralded
-- name    : ConstOverheadCompile.Main.Supplement.prepare_taylor_heralded
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-08T03:23:30.444537+00:00
-- url     : https://prove2.me/theorems/fa1e7066-04cc-57c3-89e2-55a65fa16284
-- title:
--   Heralded Taylor-weight preparation with linear cost
-- statement:
--   For positive K and precision m, prepare the normalized Taylor weights proportional to pi^k/k!, with arbitrary normalized garbage, on a heralded branch of a unitary Clifford+T computation. The projected state is within 2^-m of a positive constant-amplitude multiple of the target. Both gate count and total register width are O(K log(K+1)+m), uniformly in K and m. This isolates the four factorial samplers and SELECT-based reweighting from amplification.
-- source:
--   Supporting theorem for Lemma 12 of Quantum circuit compilation with constant overhead, STOC 2027 submission #397, Appendix C.2.

import Mathlib
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient

namespace ConstOverheadCompile.Main.Supplement
open QAlgorithms ConstOverheadCompile.Main in
theorem prepare_taylor_heralded :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ K m : ℕ, 1 ≤ K → 1 ≤ m →
      ∃ (b a : ℕ) (U : Circuit CliffordT ((kWidth K+b)+a))
        (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b)) (p : ℝ),
        δ ≤ p ∧ p ≤ 1 ∧
        (((kWidth K+b+a : ℕ) : ℝ) ≤ C*((K:ℝ)*(kWidth K:ℝ)+m)) ∧
        (U.size : ℝ) ≤ C*((K:ℝ)*(kWidth K:ℝ)+m) ∧
        (∀ k, ‖g k‖ = 1) ∧
        let ψ := ∑ k : Fin (K+1), (Real.sqrt (alphaK K k) : ℂ) • kTensor (kWidth K) k (g k)
        ‖ψ‖ = 1 ∧
        ‖projZero (act U.unitary (zeroKet ((kWidth K+b)+a))) - (p:ℂ) • ψ‖ ≤ ((1:ℝ)/2)^m := by sorry
end ConstOverheadCompile.Main.Supplement
