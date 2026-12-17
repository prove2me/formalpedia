-- Prove2me | Theorems.hex_ec.hex_93.Thm_ContractMechDesigner_corollary_C_1
-- name    : ContractMechDesigner.corollary_C_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:52.828647+00:00
-- url     : https://prove2.me/theorems/ec935634-9f1d-5a3f-9bf9-b4bb9e6c2182
-- title:
--   Corollary C.1 — contracts with equal expected payments are equivalent
-- statement:
--   If two contracts $t,t'\in\mathbb R^m_+$ satisfy $\langle t,\gamma_i\rangle=\langle t',\gamma_i\rangle$ for every agent $i$, then $M^\star_t=M^\star_{t'}$ and the principal's utility is the same under both contracts.
--
--   Differences from the source:
--   none.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Corollary C.1, p. 30 (PDF 31)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Corollary C.1, p. 30 (PDF 31): if two contracts `t, t' ∈ ℝ^m_+` give every agent the
same expected payment, `⟨t, γ_i⟩ = ⟨t', γ_i⟩`, their optimal mechanisms `M*_t` and `M*_{t'}` are
identical and the principal's utility is the same under both. -/
theorem corollary_C_1 {n m : ℕ} (I : Instance n m) (t t' : Fin m → ℝ) (ht : IsContract t)
    (ht' : IsContract t') (h : ∀ i, payment I t i = payment I t' i) :
    optMech I t = optMech I t' ∧ principalUtility I t = principalUtility I t' := by sorry

end ContractMechDesigner
