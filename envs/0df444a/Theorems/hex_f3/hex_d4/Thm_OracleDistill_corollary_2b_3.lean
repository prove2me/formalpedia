-- Prove2me | Theorems.hex_f3.hex_d4.Thm_OracleDistill_corollary_2b_3
-- name    : OracleDistill.corollary_2b_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:52.206737+00:00
-- url     : https://prove2.me/theorems/f3d472ae-62f2-5297-9a42-4c9445301b8c
-- title:
--   Corollary 2b.3 — balanced family: T_OD = Ω(Mr)
-- statement:
--   (Lower bound for distilling balanced oracles with label-independent KL matrices; arXiv:2609.31596v1, Corollary 2b.3, p. 89). Let `F_B ⊂ F` be the set of balanced functions, `|f^{−1}(1)| = N/2`. Any OD protocol as in Theorem 2b that distills `O_{F_B}` into itself has query complexity `T_OD = Ω(M_r)`. (One universal constant; `n ≥ 1`; one response qubit; purified ancilla.)
--
--   Differences from the source:
--   - encoding: Ω(M_r) → ∃ c > 0 before n ≥ 1, r, ϵ ≤ 1/2 and the protocol (one response qubit); reason: reading R1; n ≥ 1 gives |F_B| ≥ 2
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 2b.3, p. 89

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Corollary 2b.3** (Lower bound for distilling balanced oracles with label-independent KL
matrices; arXiv:2609.31596v1, Corollary 2b.3, p. 89). Let `F_B ⊂ F` be the set of balanced
functions, `|f^{−1}(1)| = N/2`. Any OD protocol as in Theorem 2b that distills `O_{F_B}` into itself
has query complexity `T_OD = Ω(M_r)`.
(One universal constant; `n ≥ 1`; one response qubit; purified ancilla.) -/
theorem corollary_2b_3 :
    ∃ c : ℝ, 0 < c ∧ ∀ (n r : ℕ), 1 ≤ n → ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits 1) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) (balancedSet n) ϵ →
        (∃ C : ℕ → Matrix (Kr n r) (Kr n r) ℂ,
          ∀ t < T, ∀ f ∈ balancedSet n, KLC r (Q.preProj f t) (C t)) →
        c * (Mr n r : ℝ) ≤ T := by sorry

end OracleDistill
