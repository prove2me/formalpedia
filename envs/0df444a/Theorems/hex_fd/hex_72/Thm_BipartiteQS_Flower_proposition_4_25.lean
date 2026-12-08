-- Prove2me | Theorems.hex_fd.hex_72.Thm_BipartiteQS_Flower_proposition_4_25
-- name    : BipartiteQS.Flower.proposition_4_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:30.948111+00:00
-- url     : https://prove2.me/theorems/fd7294dc-bad2-5226-8208-8932cff322e9
-- title:
--   Proposition 4.25 — m = ⌊(log d)^3⌋ twisting unitaries give E_C ≥ (1−ε) log d + 3 log log d − 3, E_sq = ½ log d + log m + 1, K_D ≤ 6 log log d + 2 (corrected: E_sq via log m; E_C/K_D rates)
-- statement:
--   For every $\varepsilon>0$ there is $D$ such that for every finite abelian group $G$ with $d=|G|\ge D$ and every Fourier transform $U$ of $G$ the following holds with $m=\lfloor(\log d)^3\rfloor$: there is a set of $m$ (distinct) unitaries $V_1,\dots,V_m$ on $\mathbb C^G$ such that the state $\rho^{AA'BB'}$ defined by the purification
--   $$|\psi\rangle=\frac1{\sqrt{2dm}}\sum_{i\in G,\ j\in\{0,1\},\ k=1\dots m}|i\rangle^A|jk\rangle^{A'}|i\rangle^B|jk\rangle^{B'}V_kU_j|i\rangle^C,\qquad U_0=\mathbb 1,\ U_1=U,$$
--   (cut $AA'|BB'$) satisfies
--   $$E_C(\rho^{AA'BB'})\ge(1-\varepsilon)\log d+3\log\log d-3,\qquad E_{sq}(\rho^{AA'BB'})=\tfrac12\log d+\log m+1,\qquad K_D(\rho^{AA'BB'})\le6\log\log d+2,$$
--   logarithms base 2. Hence $K_D\ll E_{sq}\ll E_C$ is possible.
--
--   Differences from the source:
--   - reading: a set of m = (log d)^3 unitaries V_k, with (log d)^3 in general not an integer → m = ⌊(log₂ d)^3⌋₊ and an injective family V : Fin m → unitaries; reason: the number of unitaries must be a natural number; the floor keeps log m ≤ 3 log log d, so the printed K_D bound 2(1 + log m) ≤ 6 log log d + 2 of the proof (p. 149) holds as printed, and the E_C bound (1 − ε) log d + log m − 3 of the proof loses at most log((log d)^3/m) ≤ 1, absorbed for large d by running the [HLSW04] step with ε/2; the two readings agree when (log d)^3 is an integer (d = 2^ℓ)
--   - correction: E_sq(ρ^{AA′BB′}) = ½ log d + 3 log log d + 1 → E_sq = ½ log d + log₂ m + 1 with m = ⌊(log₂ d)^3⌋; reason: the proof (p. 149) computes E_sq = ½ log d + log m + 1 for every choice of unitaries V_k (½I(AA′;BB′) = ½(2 log 2dm − log d) with trivial extension, matched by Lemma 4.22 for each pair {V_k|i⟩}, {V_kU_1|i⟩}); "3 log log d" is log m at m = (log d)^3, so for integer m ≠ (log d)^3 the printed equality is false (e.g. d = 2^5: (log d)^3 = 125 = m, equal; d = 3·2^20: (log d)^3 ≈ 10056.6 is not an integer, so no integer m has log m = 3 log log d); the printed value is recovered whenever (log d)^3 is an integer
--   - correction: E_C and K_D as printed in Table 3.1 (p. 93), lim_{ε→0} inf_{Λ∈LOCC} {m/n | δ(Λ(P_{ψ⁻}^{⊗n}), ρ^{⊗m}) ≤ ε} and lim_{ε→0} inf_{Λ∈LOCC} {m/n | δ(Λ(ρ^{⊗n}), γ_m) ≤ ε} → entCost with the cost ratio n/m (singlets per copy, minimised) and distKey with sup of m/n (key bits per copy, maximised); reason: as printed both infima are 0, attained at m = 0 (zero copies of ρ, resp. a key of length 0, are reached exactly), so E_C ≡ K_D ≡ 0 and the m/n of the cost row is copies per singlet, the inverse of a cost; the cited definitions [HHT01], [DW04, HHHO05c] and the text (E_C ≥ E_sq ≥ K_D in this proof, Prop. 4.18 and [HHHO05c]) fix the orientation; the same inversion affects every row of Table 3.1 (captain brief, Table 3.1 pitfall)
--   - reading: Table 3.1 has no limit in the number of copies → E_C uses liminf over the number m of copies of ρ (E_C⁻) and K_D uses limsup over the number n of copies (K_D⁺), each after the ε-limit as a monotone sup / inf over ε > 0; reason: E_C and K_D are asymptotic rates in [HHT01], [DW04, HHHO05c]; liminf ≤ limsup, so a lower bound on E_C⁻ and an upper bound on K_D⁺ imply the bounds for every reading between them
--   - generalization: U_1 a Fourier transform (of Z_d) → IsFourierTransform U for any finite abelian group G with |G| = d and any bijection onto its characters; reason: specializes to the Fourier transform of Z_d; E_sq uses Lemma 4.22 in its general-group form; the E_C and K_D bounds of the proof use only the ensemble {V_k|i⟩} and the 2m-dimensional register A′, not the form of U; a relabelling of the columns of U is a local controlled unitary on AA′ and BB′, which leaves E_C, E_sq and K_D unchanged
--   - encoding: for all ε > 0 and large enough d, there exists a set of m unitaries → ∀ ε > 0, ∃ D : ℕ, ∀ G with D ≤ |G|, ∀ Fourier U, ∃ injective unitary V; reason: literal; D depends only on ε
--   - encoding: E_C, K_D real-valued with real bounds → values in [0, ∞] (ENNReal) compared with ENNReal.ofReal of the printed real bounds; reason: rates may be infinite; ofReal clamps a negative bound to 0, where the lower bound on E_C ≥ 0 holds anyway, and the K_D bound 6 log log d + 2 is positive for d ≥ 2
--   - encoding: δ the trace distance ½‖·‖₁ (eq. (6)), P_{ψ⁻} the singlet, LOCC, ρ^{⊗n}, γ_m (Definition 3.2), E_sq (Definition 4.1) → traceDistance (½ WildeQIT.traceNorm), singlet = |ψ⁻⟩⟨ψ⁻|, published WildeQIT.EntManip.IsLOCC, published DHRUniq.tensorPowMat, IsGammaState with shields Fin sa × Fin sb of any finite dimension, published Dependency50.P19.squashed; reason: literal; same instances
--   - encoding: Hence, K_D ≪ E_sq ≪ E_C is possible → not a separate clause; reason: an informal consequence of the three bounds as d → ∞ (gaps of order ½ log d)
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Proposition 4.25, p. 148

import Mathlib
import Definitions.hex_0f.hex_e4.Def_BipartiteQS_Flower_IsFourierTransform
import Definitions.hex_d1.hex_59.Def_BipartiteQS_Flower_Operational
import Definitions.hex_f9.hex_a7.Def_BipartiteQS_Flower_TwistedFlower

noncomputable section

open scoped ENNReal

namespace BipartiteQS.Flower

open QAlgorithms.Papers.Independent.Dependency50.P19 (squashed)

/-- Proposition 4.25, Christandl 2006, arXiv:quant-ph/0604183v1, p. 148: for every `ε > 0` there
is `D` such that for every finite abelian group `G` with `d = |G| ≥ D` and every Fourier transform
`U` of `G`, there is a set of `m = ⌊(log d)^3⌋` (distinct) unitaries `V_k` for which the state `ρ^{AA'BB'}` with
purification `(2dm)^{-1/2} Σ |i⟩|jk⟩|i⟩|jk⟩ V_k U_j|i⟩` satisfies
`E_C ≥ (1 − ε) log d + 3 log log d − 3`, `E_sq = ½ log d + log m + 1` and
`K_D ≤ 6 log log d + 2` (logarithms base 2). -/
theorem proposition_4_25 :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      D ≤ Fintype.card G → ∀ U : Matrix G G ℂ, IsFourierTransform U →
        ∃ V : Fin ⌊(Real.logb 2 (Fintype.card G)) ^ 3⌋₊ → Matrix G G ℂ,
          Function.Injective V ∧ (∀ k, V k ∈ Matrix.unitaryGroup G ℂ) ∧
          ENNReal.ofReal ((1 - ε) * Real.logb 2 (Fintype.card G) +
              3 * Real.logb 2 (Real.logb 2 (Fintype.card G)) - 3) ≤
            entCost (twistedFlowerState U V) ∧
          squashed (twistedFlowerState U V) =
            (1 / 2 : ℝ) * Real.logb 2 (Fintype.card G) +
              Real.logb 2 (⌊(Real.logb 2 (Fintype.card G)) ^ 3⌋₊ : ℝ) + 1 ∧
          distKey (twistedFlowerState U V) ≤
            ENNReal.ofReal (6 * Real.logb 2 (Real.logb 2 (Fintype.card G)) + 2) := by sorry

end BipartiteQS.Flower
