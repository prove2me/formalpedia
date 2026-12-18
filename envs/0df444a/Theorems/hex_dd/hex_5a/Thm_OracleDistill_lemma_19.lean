-- Prove2me | Theorems.hex_dd.hex_5a.Thm_OracleDistill_lemma_19
-- name    : OracleDistill.lemma_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:59.370934+00:00
-- url     : https://prove2.me/theorems/dd5a5c28-1466-50a3-838b-a659f5dcb3b0
-- title:
--   Lemma 19 — finite-n distillation under i.i.d. depolarizing noise with explicit L0
-- statement:
--   (Distillation under i.i.d. depolarizing noise at finite `n`; arXiv:2609.31596v1, Lemma 19, p. 55). The two-stage protocol distills the family of i.i.d.-depolarizing Boolean oracles `Õ^iid_F` with per-qubit error rate `p` into `O_F` with precision `ϵ` and query complexity `T_OD = 2L`, `L = ⌈L₀⌉`, `L₀ = (16(3 − 2p_t)/(1 − 2p_t)²)(1/η) ln(12m/ϵ)` (C34), provided `p < 3/4`, `p_eff ≤ min{α_seq, 1/2}`, and `min{2b(n) + E₀, D(α_seq‖p_eff)} > (1/n) log₂(48n(L₀ + 1)/ϵ)` (C35). The query states are generated from a seed whose EOC hold for `r` errors, with matched query power `η`; the protocol uses the sequential recovery and the threshold `w* = ηL/2`. Standing assumptions of App. C (PDF 48): `r = ⌊αn⌋`, `α ∈ (0, 1/2]`, `r_seq = ⌊α_seq n⌋`, `α_seq ∈ (α, 1]`, `n ≥ 1/(α_seq − α)`. Encoded: `p ≥ 0`, `ϵ > 0`, `η > 0`, `m ≥ 1`; the protocol is `iidDistilled` (any admissible test order).
--
--   Differences from the source:
--   - encoding: "the two-stage protocol" with L = ⌈L₀⌉, w* = ηL/2 and the sequential recovery → iidDistilled Θ_s ord p ϵ (stage 1 on all n+m qubits, stage 2, seqRec) for every admissible order; reason: the protocol as described on PDF 55; T_OD = 2L is the number of raw calls of the definition
--   - encoding: condition (C35), whose entries are +∞ at p = 0 → Cond35 in EReal; reason: reading R2 of the brief (p = 0 boundary)
--   - encoding: p a per-qubit error rate, ϵ a precision, η the matched query power, m response qubits → 0 ≤ p, 0 < ϵ, 0 < η, 1 ≤ m; reason: L₀ contains 1/η and ln(12m/ϵ): the paper's quantities are positive; same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 19, p. 55

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_b1.hex_d1.Def_OracleDistill_IidProtocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 19** (Distillation under i.i.d. depolarizing noise at finite `n`; arXiv:2609.31596v1,
Lemma 19, p. 55). The two-stage protocol distills the family of i.i.d.-depolarizing Boolean oracles
`Õ^iid_F` with per-qubit error rate `p` into `O_F` with precision `ϵ` and query complexity
`T_OD = 2L`, `L = ⌈L₀⌉`, `L₀ = (16(3 − 2p_t)/(1 − 2p_t)²)(1/η) ln(12m/ϵ)` (C34), provided `p < 3/4`,
`p_eff ≤ min{α_seq, 1/2}`, and `min{2b(n) + E₀, D(α_seq‖p_eff)} > (1/n) log₂(48n(L₀ + 1)/ϵ)` (C35).
The query states are generated from a seed whose EOC hold for `r` errors, with matched query power
`η`; the protocol uses the sequential recovery and the threshold `w* = ηL/2`.
Standing assumptions of App. C (PDF 48): `r = ⌊αn⌋`, `α ∈ (0, 1/2]`, `r_seq = ⌊α_seq n⌋`,
`α_seq ∈ (α, 1]`, `n ≥ 1/(α_seq − α)`. Encoded: `p ≥ 0`, `ϵ > 0`, `η > 0`, `m ≥ 1`; the protocol is
`iidDistilled` (any admissible test order). -/
theorem lemma_19 {n m : ℕ} (hm : 1 ≤ m) (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hαs0 : α < αseq) (hαs1 : αseq ≤ 1) (hn : 1 / (αseq - α) ≤ (n : ℝ)) (Θs : Bits n → ℂ)
    (hΘ : IsUnitVec Θs) (hEOC : EOC Θs (Nat.floor (α * n))) (hη : 0 < matchedPower Θs)
    (ϵ : ℝ) (hϵ : 0 < ϵ) (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 3 / 4)
    (hpeff : peffOf p ≤ min αseq (1 / 2))
    (h35 : Cond35 Θs (Nat.floor (α * n)) (Nat.floor (αseq * n)) m α αseq p ϵ)
    (ord : List (Bits n)) (hord : AdmissibleOrder n (Nat.floor (αseq * n)) ord)
    (f : Bits n → Bits m) :
    dnorm (iidDistilled Θs ord p ϵ (iidDepolOracle p f) - boolOracle f) ≤ ϵ := by sorry

end OracleDistill
