-- Prove2me | Theorems.hex_dd.hex_8d.Thm_OracleDistill_corollary_2b_1
-- name    : OracleDistill.corollary_2b_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:39.251755+00:00
-- url     : https://prove2.me/theorems/dd8d724f-0554-5b0d-899b-41c2ef84d09e
-- title:
--   Corollary 2b.1 — Grover family: T_OD = Ω(Mr)
-- statement:
--   (Lower bound for distilling Grover oracles with label-independent KL matrices; arXiv:2609.31596v1, Corollary 2b.1, p. 89). Any OD protocol as in Theorem 2b that distills the family of ideal Grover oracles `O_{F_G}` into itself has query complexity `T_OD = Ω(M_r)`. (One universal constant; `n ≥ 1` so that `|F_G| ≥ 2`; purified ancilla.)
--
--   Differences from the source:
--   - encoding: Ω(M_r) → ∃ c > 0 before n ≥ 1, r, ϵ ≤ 1/2 and the protocol; reason: reading R1; n ≥ 1 gives |F_G| ≥ 2 as Theorem 2b requires
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 2b.1, p. 89

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Corollary 2b.1** (Lower bound for distilling Grover oracles with label-independent KL matrices;
arXiv:2609.31596v1, Corollary 2b.1, p. 89). Any OD protocol as in Theorem 2b that distills the family
of ideal Grover oracles `O_{F_G}` into itself has query complexity `T_OD = Ω(M_r)`.
(One universal constant; `n ≥ 1` so that `|F_G| ≥ 2`; purified ancilla.) -/
theorem corollary_2b_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ (n r : ℕ), 1 ≤ n → ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits 1) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) (groverSet n) ϵ →
        (∃ C : ℕ → Matrix (Kr n r) (Kr n r) ℂ,
          ∀ t < T, ∀ f ∈ groverSet n, KLC r (Q.preProj f t) (C t)) →
        c * (Mr n r : ℝ) ≤ T := by sorry

end OracleDistill
