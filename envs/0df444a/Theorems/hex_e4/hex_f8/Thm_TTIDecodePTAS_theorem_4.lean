-- Prove2me | Theorems.hex_e4.hex_f8.Thm_TTIDecodePTAS_theorem_4
-- name    : TTIDecodePTAS.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:35.5999+00:00
-- url     : https://prove2.me/theorems/e4f82e1f-6cc6-5e77-92d4-bce7861fc464
-- title:
--   Theorem 4 — Algorithm 1 finds a minimum-weight $r$-light error, in $L^2(\log L)^{O(1/\varepsilon)}$ operations
-- statement:
--   Let $C$ be a code in plaquette normal form, $L=s_0 2^{i_0}$, and fix a shifted dissection, a portal parameter $m'$ ($m=(3m'-2)q$), a lightness $r$ and a syndrome $\sigma$.
--
--   1. **Correctness.** For every tie-breaking rule, Algorithm 1 reports that no solution exists exactly when no $r$-light error has syndrome $\sigma$; otherwise it outputs an $r$-light error with syndrome $\sigma$ whose weight is minimum among all $r$-light errors with syndrome $\sigma$.
--   2. **Time.** For all constants $c_1,c_2>0$ there is $K$, independent of $s_0$, such that for every $\varepsilon>0$ and every $s_0\ge1$ there is $C_\varepsilon$ (depending on $s_0$) with: if $m\le c_1\log_2 L/\min(\varepsilon,1)$ and $r\le c_2/\min(\varepsilon,1)$, then the operation count of Algorithm 1 is at most
--   $$C_\varepsilon\,L^2(\log_2 L)^{K/\min(\varepsilon,1)}\qquad(L\ge2).$$
--
--   This is the algorithmic half of the PTAS: optimal $r$-light errors can be found in nearly linear time in the number of qubits.
--
--   **Formalization Note** "Time complexity" is the operation count defined by the loops of Algorithm 1 (`opCount`), and $C_\varepsilon$ may depend on $s_0$ and the code.
--
--   Differences from the source:
--   - reading: m = O((1/ε) log L), r = O(1/ε), time L²(log L)^{O(1/ε)} → ∀ c₁ c₂ > 0 ∃ K ∀ ε > 0 ∀ s₀ ≥ 1 ∃ C_ε: m ≤ c₁ log₂ L/min(ε,1) ∧ r ≤ c₂/min(ε,1) ⇒ opCount ≤ C_ε L²(log₂ L)^{K/min(ε,1)}; reason: asymptotic notation with ε fixed; the base-case cost 2^{O(s₀²)} is a constant factor (p. 9), so only C_ε depends on s₀; min(ε,1) keeps every ε > 0 in the domain (the paper treats ε as small)
--   - reading: "time complexity" of Algorithm 1 → the operation count defined by its loops (unit per enumerated f, f⁺ and exhaustive-search candidate, four lookups, and the number of qubits of the square per Pauli addition/comparison); reason: the paper counts exactly these loops in Eqs. (2)–(4)
--   - generalization: 2D TTI code, L and s₀ powers of two, valid syndromes → any code data in plaquette normal form, L = s₀·2^{i₀} with any s₀ ≥ 1, any σ ∈ 𝔽₂^{generators}; reason: the printed case is an instance; neither the algorithm nor its count uses topological order, the string-operator structure or validity of σ
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Theorem 4, p. 8 (PDF 8), proof pp. 8–9

import Mathlib
import Definitions.hex_f0.hex_c5.Def_TTIDecodePTAS_DynamicProgram

namespace TTIDecodePTAS

/-- **Theorem 4** (p. 8). (Correctness) For every shifted dissection of `L = s₀ 2^{i₀}`, every portal
parameter `m'`, every `r`, every syndrome `σ` and every tie-breaking rule, Algorithm 1 returns no
error exactly when no `r`-light error has syndrome `σ`, and otherwise returns an `r`-light error with
syndrome `σ` of minimum weight among the `r`-light errors with syndrome `σ`.
(Time) For all constants `c₁, c₂ > 0` there is `K` (independent of `s₀`) such that for every `ε > 0`
and every base side `s₀ ≥ 1` there is `C_ε` (which may depend on `s₀`) with:
whenever `m = (3m' − 2)q ≤ c₁ log₂ L / min(ε,1)` and `r ≤ c₂ / min(ε,1)`, the operation count of
Algorithm 1 is at most `C_ε L² (log₂ L)^{K/min(ε,1)}`. -/
theorem theorem_4 (C : TTICode) :
    (∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → ∀ D : Shift, D.Valid s0 i0 →
      ∀ (m' r : ℕ) (σ : Gen C L → ZMod 2) (sel : Finset (Err L C.q) → Option (Err L C.q)),
        IsMinSelector C sel →
        (algorithm1 C s0 i0 D m' r σ sel = none ↔
            ¬ ∃ e : Err L C.q, IsRLight s0 i0 D m' r e ∧ syndrome C e = σ) ∧
        ∀ e : Err L C.q, algorithm1 C s0 i0 D m' r σ sel = some e →
          IsRLight s0 i0 D m' r e ∧ syndrome C e = σ ∧
          ∀ e' : Err L C.q, IsRLight s0 i0 D m' r e' → syndrome C e' = σ → weight e ≤ weight e') ∧
    (∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ → ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∀ s0 : ℕ, 1 ≤ s0 → ∃ Cε : ℝ,
      ∀ (i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 2 ≤ L → ∀ D : Shift, D.Valid s0 i0 →
        ∀ m' r : ℕ, (portalBound C.q m' : ℝ) ≤ c₁ * Real.logb 2 L / min ε 1 →
          (r : ℝ) ≤ c₂ / min ε 1 →
          (opCount C s0 i0 D m' r L : ℝ) ≤ Cε * (L : ℝ) ^ 2 * (Real.logb 2 L) ^ (K / min ε 1)) := by sorry

end TTIDecodePTAS
