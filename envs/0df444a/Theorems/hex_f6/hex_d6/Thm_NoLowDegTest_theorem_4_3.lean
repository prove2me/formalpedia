-- Prove2me | Theorems.hex_f6.hex_d6.Thm_NoLowDegTest_theorem_4_3
-- name    : NoLowDegTest.theorem_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:16.668079+00:00
-- url     : https://prove2.me/theorems/f6d68959-e99c-54ba-bdb6-a53bce51de35
-- title:
--   Theorem 4.3 — $P_{\mathrm{opt}}$ for learning codeword states $=q^{-k}(\sum_s\sqrt{\Pr[Ge_t=s]})^2=q^{H_{1/2}(Ge_t)-k}=\mathrm{BC}(c^\perp+e_t,U_n)^2$
-- statement:
--   Let $q$ be prime, $n\ge1$, $C\subseteq\mathbb F_q^n$ a linear code of dimension $k$ with generator matrix $G\in\mathbb F_q^{k\times n}$ (rows a basis of $C$), $t\in\mathbb N$ and $e_t\sim\mathcal E^t_{n,q}$. Given $t$ copies of a state uniformly chosen from $\{|\psi_c\rangle:c\in C\}$, the optimal success probability for identifying $c$, which is achieved by the pretty-good measurement, is
--   $$P_{\mathrm{opt}}=\frac1{q^k}\Big(\sum_{s\in\mathbb F_q^k}\sqrt{\Pr[Ge_t=s]}\Big)^2=q^{H_{1/2}(Ge_t)-k}.$$
--   Equivalently, if $c^\perp$ is uniform on $C^\perp$ (independent of $e_t$) and $X=c^\perp+e_t$, then $P_{\mathrm{opt}}=\mathrm{BC}(X,U_n)^2$.
--
--   Differences from the source:
--   - encoding: block length n → a nonempty finite index type ι; reason: n ≥ 1; at n = 0 the Hilbert space of t ≥ 1 copies is trivial
--   - encoding: pretty-good measurement {ρ^{−1/2}|ϕ′_i⟩⟨ϕ′_i|ρ^{−1/2}} (sums to the support projector Π) → the same operators with I − Π added to one fixed outcome; reason: completion to a POVM; every ensemble vector lies in the support, so no success probability changes
--   - encoding: P_opt = max over all POVMs of the average success probability → (∀ POVM M, average success ≤ value) ∧ the PGM is a POVM attaining the value; reason: the same statement as "the maximum exists, equals the value and is attained by the PGM"
--   - encoding: ensemble {|ψ_c⟩^{⊗t}} with p_c = 1/|C| → PGM of the vectors |C|^{−1/2} |ψ_c⟩^{⊗t}, completed on the outcome c = 0; reason: Section 4.1's ϕ′_i = √p_i ϕ_i
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Theorem 4.3, p. 22

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_98.hex_b0.Def_NoLowDegTest_Learning

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

open Classical in
/-- Theorem 4.3, arXiv:2608.00265v1, p. 22: given `t` copies of a state uniformly chosen from
`{|ψ_c⟩ : c ∈ C}` (`C ⊆ F_q^n` of dimension `k`, generator matrix `G` whose rows are a basis of `C`),
the optimal success probability for identifying `c`, achieved by the pretty-good measurement, is
`P_opt = q^{−k}(∑_{s∈F_q^k} √Pr[Ge_t = s])² = q^{H_{1/2}(Ge_t) − k}`; equivalently
`P_opt = BC(X, U_n)²` for `X = c^⊥ + e_t`, `c^⊥` uniform on `C^⊥`. -/
theorem theorem_4_3 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsBasisRows G C) (t : ℕ) :
    let ψ : C → (Fin t → ι) → ℂ := fun c => tensorPow (phaseState (c : ι → ZMod q)) t
    let val : ℝ := ((q : ℝ) ^ k)⁻¹ * (∑ s : Fin k → ZMod q, Real.sqrt (synProb G t s)) ^ 2
    let PGM := pgm (fun c : C => ((Real.sqrt (Nat.card C : ℝ))⁻¹ : ℂ) • ψ c) 0
    (∀ M : C → Matrix (Fin t → ι) (Fin t → ι) ℂ, IsPOVM M →
        (Nat.card C : ℝ)⁻¹ * ∑ c, succProb M c (ψ c) ≤ val) ∧
      IsPOVM PGM ∧ (Nat.card C : ℝ)⁻¹ * ∑ c, succProb PGM c (ψ c) = val ∧
      val = (q : ℝ) ^ (renyiHalf q (synProb G t) - k) ∧
      val = bhatt (dualPlusErrLaw C t) uniformLaw ^ 2 := by sorry

end NoLowDegTest
