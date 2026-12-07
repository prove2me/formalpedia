-- Prove2me | Theorems.hex_fe.hex_b2.Thm_TTIDecodePTAS_theorem_1
-- name    : TTIDecodePTAS.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:48.479611+00:00
-- url     : https://prove2.me/theorems/feb2233c-01f4-5dfb-8516-1f9ca746f970
-- title:
--   Theorem 1 — a PTAS for minimum-weight decoding of every 2D TTI code
-- statement:
--   Let $C$ be a 2D TTI code (translation-invariant stabilizer code on the periodic $L\times L$ lattice with topological order). There is a constant $K$, depending only on $C$, such that for every $\varepsilon>0$ there is a constant $C_\varepsilon$ and:
--
--   1. a **randomized** program that, for every $L\ge2$ and every valid syndrome $\sigma$, halts on every random string within logarithmic cost
--   $$C_\varepsilon\,L^2(\log_2L)^{K/\min(\varepsilon,1)}$$
--   and with probability at least $1/4$ outputs a $(1+\varepsilon)$-approximation to the minimum-weight decoding problem for $\sigma$ (an error with syndrome $\sigma$ of weight at most $(1+\varepsilon)$ times the minimum);
--   2. a **deterministic** program that, for every $L\ge2$ and every valid syndrome, always outputs a $(1+\varepsilon)$-approximation, within logarithmic cost $C_\varepsilon L^4(\log_2L)^{K/\min(\varepsilon,1)}$ and logarithmic space $C_\varepsilon L^2(\log_2L)^{K/\min(\varepsilon,1)}$.
--
--   Minimum-weight decoding of topological codes is NP-hard, and this is the first polynomial-time approximation scheme for it.
--
--   **Formalization Note** Programs run on the logarithmic-cost RAM; the randomized program reads its random bits from the input, and the probability is the fraction of random strings on which it succeeds.
--
--   Differences from the source:
--   - reading: "2D TTI code" (pp. 3–5) → plaquette-normal-form code data with IsTwoDimTTI = commuting generators for large L ∧ distance → ∞ ∧ the Sec. II string-operator structure (transport of excitations along one dual step on the corners of the two plaquettes; local neutrality); reason: the paper reduces to this coarse-grained normal form without loss of generality and imports the string-operator facts from [Yos11, Haa13, Bom14] (pp. 3–5)
--   - reading: O(1/ε) in the exponents → ∃ K (depending only on C) ∀ ε > 0 ∃ C_ε, bounds C_ε L^a(log₂ L)^{K/min(ε,1)} for every L ≥ 2; reason: asymptotic notation with ε fixed; min(ε,1) keeps every ε > 0 in the domain (the paper treats ε as small)
--   - reading: algorithm, time and space complexity, success probability → programs of the published logarithmic-cost RAM, time = logarithmic cost, space = CountingLinExt33.SpaceWithin, R(L) uniform random bits in the input, probability = fraction of random strings, worst-case time over all strings; reason: an existence statement about algorithms needs a fixed machine; logarithmic cost differs from a word RAM by polylogarithmic factors absorbed in (log L)^{K}
--   - encoding: "approximation ratio 1 + ε" for valid syndromes → output with syndrome σ and weight ≤ (1+ε)|e₀| for every e₀ with syndrome σ, for every σ that is the syndrome of an error; reason: same instances
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Theorem 1, p. 5 (PDF 5); proof p. 17; general L, Sec. VIII A, pp. 17–18

import Mathlib
import Definitions.hex_a4.hex_e4.Def_TTIDecodePTAS_Decoder

namespace TTIDecodePTAS

/-- **Theorem 1** (p. 5). For every 2D TTI code there is a constant `K` such that for every
`ε > 0` there are a randomized program, with running time `C_ε L² (log₂ L)^{K/min(ε,1)}` on every
random string, that outputs a `(1 + ε)`-approximation to the minimum-weight decoding problem with
probability at least `1/4`, and a deterministic program that always outputs one, with running time
`C_ε L⁴ (log₂ L)^{K/min(ε,1)}` and space `C_ε L² (log₂ L)^{K/min(ε,1)}`; for every `L ≥ 2` and every
valid syndrome. -/
theorem theorem_1 (C : TTICode) (hC : IsTwoDimTTI C) :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ (Cε : ℝ) (progR : List MinrankTW.Instr) (R : ℕ → ℕ) (progD : List MinrankTW.Instr),
        RandDecodesWithin C ε progR R
          (fun L => Cε * (L : ℝ) ^ 2 * (Real.logb 2 L) ^ (K / min ε 1)) (1 / 4) ∧
        DetDecodesWithin C ε progD
          (fun L => Cε * (L : ℝ) ^ 4 * (Real.logb 2 L) ^ (K / min ε 1))
          (fun L => Cε * (L : ℝ) ^ 2 * (Real.logb 2 L) ^ (K / min ε 1)) := by sorry

end TTIDecodePTAS
