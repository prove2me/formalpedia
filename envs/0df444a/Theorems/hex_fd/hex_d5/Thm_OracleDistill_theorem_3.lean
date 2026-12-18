-- Prove2me | Theorems.hex_fd.hex_d5.Thm_OracleDistill_theorem_3
-- name    : OracleDistill.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:07.165688+00:00
-- url     : https://prove2.me/theorems/fdd597a5-f042-5d9b-a7a9-d4c4036b5fb1
-- title:
--   Theorem 3 — threshold theorem for Boolean oracle problems: noisy queries beat T_C below p_th(c, q)
-- statement:
--   (Threshold theorem for Boolean oracle problems; arXiv:2609.31596v1, Theorem 3, p. 18). Every Boolean oracle problem with budget exponent `0 < c < 1` and `log₂ m = o(n)` retains a quantum advantage in query complexity for all sufficiently large `n` when the quantum algorithm queries the i.i.d.-depolarizing oracle with any constant per-qubit error rate `p` below a positive constant threshold `p* = p_th(c, q)` (42) that depends only on `c` and `q`, where `p_th` is the distillation threshold of Theorem 1b. The loss in success probability compared to the noiseless quantum algorithm is an arbitrarily small constant. Formalized: `T_C(n)` is the classical query complexity at success probability `p^s_C` (minimum over all classical-access algorithms), `T_Q(n) ≥ 1` the queries of one fixed quantum algorithm with success probability `p^s_Q`, `c = liminf (1/n) log₂(T_C/T_Q)`, `q = limsup (1/n) log₂ T_Q` (finite under these hypotheses). Conclusion: `p* > 0`, and for every `p ∈ [0, p*)` and `δ ∈ (0, p^s_Q)`, for all large `n` some algorithm querying `D_p^{⊗(n+m)} ∘ O_f` uses strictly fewer than `T_C(n)` queries and succeeds with probability at least `p^s_Q − δ` on every instance.
--
--   Differences from the source:
--   - encoding: T_C: minimum number of classical queries at success p^s_C; T_Q of one fixed quantum algorithm; c = liminf (1/n)log₂(T_C/T_Q), q = limsup (1/n)log₂T_Q → IsClassicalQC (minimum over all classical-access QueryAlg); alg : QueryAlg with T_Q(n) ≥ 1 queries; budgetExp and queryExp in EReal (log₂ 0 = −∞); p* = pth c.toReal q.toReal; reason: c ∈ (0,1) is finite by hypothesis; q ≤ 1 is finite under the hypotheses (proof of Theorem 3, PDF 93); T_Q ≥ 1 is needed for T_C/T_Q to be defined
--   - encoding: "retains a quantum advantage … loss in success probability an arbitrarily small constant" → ∀ p ∈ [0, p*), ∀ δ ∈ (0, p^s_Q), ∃ n₀ ∀ n ≥ n₀, ∃ T < T_C(n) and an algorithm querying D_p^{⊗(n+m)} ∘ O_f with T queries and success ≥ p^s_Q − δ; reason: lean_reading of the brief: strict inequality, not an Ω bound
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Theorem 3, p. 18

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Definitions.hex_91.hex_3e.Def_OracleDistill_QueryProblems

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Theorem 3** (Threshold theorem for Boolean oracle problems; arXiv:2609.31596v1, Theorem 3,
p. 18). Every Boolean oracle problem with budget exponent `0 < c < 1` and `log₂ m = o(n)` retains a
quantum advantage in query complexity for all sufficiently large `n` when the quantum algorithm
queries the i.i.d.-depolarizing oracle with any constant per-qubit error rate `p` below a positive
constant threshold `p* = p_th(c, q)` (42) that depends only on `c` and `q`, where `p_th` is the
distillation threshold of Theorem 1b. The loss in success probability compared to the noiseless
quantum algorithm is an arbitrarily small constant.
Formalized: `T_C(n)` is the classical query complexity at success probability `p^s_C` (minimum over
all classical-access algorithms), `T_Q(n) ≥ 1` the queries of one fixed quantum algorithm with
success probability `p^s_Q`, `c = liminf (1/n) log₂(T_C/T_Q)`, `q = limsup (1/n) log₂ T_Q` (finite
under these hypotheses). Conclusion: `p* > 0`, and for every `p ∈ [0, p*)` and `δ ∈ (0, p^s_Q)`, for
all large `n` some algorithm querying `D_p^{⊗(n+m)} ∘ O_f` uses strictly fewer than `T_C(n)` queries
and succeeds with probability at least `p^s_Q − δ` on every instance. -/
theorem theorem_3 (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m) (Y : ℕ → Type)
    [∀ n, Fintype (Y n)] (X : (n : ℕ) → Set (Bits n → Bits (m n)))
    (R : (n : ℕ) → (Bits n → Bits (m n)) → Y n → Prop) (psC psQ : ℝ) (TC : ℕ → ℕ)
    (hTC : ∀ n, IsClassicalQC (X n) (R n) psC (TC n)) (TQ : ℕ → ℕ) (hTQ : ∀ n, 1 ≤ TQ n)
    (alg : (n : ℕ) → QueryAlg (Bits n × Bits (m n)) (Y n) (TQ n))
    (halg : ∀ n, (alg n).Solves (fun f => boolOracle f) (X n) (R n) psQ)
    (hc0 : 0 < budgetExp TC TQ) (hc1 : budgetExp TC TQ < 1) :
    0 < pth (budgetExp TC TQ).toReal (queryExp TQ).toReal ∧
      ∀ p : ℝ, 0 ≤ p → p < pth (budgetExp TC TQ).toReal (queryExp TQ).toReal →
        ∀ δ : ℝ, 0 < δ → δ < psQ →
          ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ T : ℕ, T < TC n ∧
            ∃ B : QueryAlg (Bits n × Bits (m n)) (Y n) T,
              B.Solves (fun f => iidDepolOracle p f) (X n) (R n) (psQ - δ) := by sorry

end OracleDistill
