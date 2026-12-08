-- Prove2me | Theorems.hex_fb.hex_25.Thm_QuantumLTF_Membership_Supplement_qht_portable_threshold_guard_numerics
-- name    : QuantumLTF.Membership.Supplement.qht_portable_threshold_guard_numerics
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T13:34:24.320213+00:00
-- url     : https://prove2.me/theorems/fb2591f3-9bfb-55eb-96c7-f025ce3cd5dd
-- title:
--   Coefficient and Horner-input bounds for the portable Hermite threshold
-- statement:
--   One uniform polynomial envelope bounds the stored Hermite coefficients and fixed-point constants. In addition, the clipped coordinate lies within nine tenths of a fixed-point unit, and the masked exponential, half-angle, and period-reduced trigonometric arguments each lie within one fixed-point unit. These bounds control all Horner evaluations in the compiled trace.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_63.hex_04.Def_Section5Verified_HermiteConstantEnvelope
open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator

theorem QuantumLTF.Membership.Supplement.qht_portable_threshold_guard_numerics :
  (∀ (K : ℕ) (γ : ℝ), 0 ≤ γ →
    ∃ M : ℕ, 100 ≤ M ∧ ∀ q p n : ℕ,
      let H := M*(2^p)*(2^q)*(n+1)
      ConstantEnvelope H K q (constants q p n K γ) ∧ (scale p).natAbs ≤ H ∧ n+1 ≤ H) ∧
  (∀ (q p k : ℕ) (z : Qubits q), 1 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 →
    let lam := (2*(k:ℤ)+1)*(scale p/2)
    let d := squareRoot p lam
    let xW := ((bitsValue z:ℤ)-(2^(q-1):ℕ))*encode p (gridSpacing (2^q))
    let uW := clip (-encode p (9/10)) (encode p (9/10)) (ratio p xW (2*d))
    |decode p uW| ≤ 9/10) ∧
  (∀ (p K k : ℕ) (u : ℤ), 1 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 → |decode p u| ≤ 9/10 →
    let lam := (2*(k:ℤ)+1)*(scale p/2)
    let e := -multiply p (if (k:ℤ)-K < 0 then lam else 0) (square p u)/((K+1:ℕ):ℤ)
    e.natAbs ≤ (scale p).natAbs) ∧
  (∀ (p : ℕ) (u : ℤ), (scale p:ℝ)⁻¹ ≤ 1/100 → |decode p u| ≤ 9/10 →
    let g := squareRoot p (scale p-square p u)
    let t := ratio p u (scale p+g)
    (square p t).natAbs ≤ (scale p).natAbs) ∧
  (∀ (p q n K : ℕ) (γ : ℝ) (θ : ℤ), (scale p:ℝ)⁻¹ ≤ 1/100 →
    let C := constants q p n K γ
    let x := phaseReduce θ C.period/4
    (square p x).natAbs ≤ (scale p).natAbs) := by sorry
