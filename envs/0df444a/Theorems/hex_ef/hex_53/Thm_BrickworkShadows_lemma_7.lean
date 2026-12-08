-- Prove2me | Theorems.hex_ef.hex_53.Thm_BrickworkShadows_lemma_7
-- name    : BrickworkShadows.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:03.902183+00:00
-- url     : https://prove2.me/theorems/ef5339ef-c93f-5f4f-9395-8ba11c97f590
-- title:
--   Lemma 7 — Clifford three-fold twirl of $W(v)^{\otimes2}\otimes W(u)$ and of $\mathbb 1^{\otimes2}\otimes W(u)$
-- statement:
--   Let $n\ge1$ and $d=2^n$. If $0\neq v\in\mathbb F_2^{2n}$, then for every $u$, $\mathbb E_{U\in\mathrm{Cl}_n(2)}U^{\otimes3}(W(v)^{\otimes2}\otimes W(u))(U^\dagger)^{\otimes3}=\frac{1}{d^2-1}\delta_{u,0}(dF-\mathbb 1_{d^2})\otimes\mathbb 1_d$ (Eq. (60)), with $F$ the flip of the first two factors; and $\mathbb E_{U\in\mathrm{Cl}_n(2)}U^{\otimes3}(\mathbb 1_d^{\otimes2}\otimes W(u))(U^\dagger)^{\otimes3}=\delta_{u,0}\mathbb 1_{d^3}$ (Eq. (61)).
--
--   Differences from the source:
--   - encoding: E_{U∈Cl_n(2)}, the uniform average over the Clifford group → uniform average over Clifford unitaries modulo global phase (cliffTwirl3), U^{⊗3} = (U ⊗ U) ⊗ U as a Kronecker product, n ∈ ℕ read as n ≥ 1; reason: U^{⊗3}(·)U^{†⊗3} does not depend on the phase; the paper averages over the finite group of order d²|Sp_{2n}(2)|
-- source:
--   arXiv:2211.09835v2, Lemma 7, p. 21

import Mathlib
import Definitions.hex_4d.hex_3e.Def_BrickworkShadows_Clifford
import Definitions.hex_c8.hex_3f.Def_BrickworkShadows_SymProjector

open scoped Kronecker

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Lemma 7, p. 21: let `n ≥ 1` and `d = 2^n`. If `0 ≠ v ∈ F₂^{2n}`, then for every
`u ∈ F₂^{2n}`, `E_{U∈Cl_n(2)} U^{⊗3}(W(v)^{⊗2} ⊗ W(u))(U†)^{⊗3} = (1/(d² − 1)) δ_{u,0}
(dF − 1_{d²}) ⊗ 1_d` (Eq. (60)), `F` the flip of the first two factors; moreover
`E_{U∈Cl_n(2)} U^{⊗3}(1_d^{⊗2} ⊗ W(u))(U†)^{⊗3} = δ_{u,0} 1_{d³}` (Eq. (61)). The average is the
uniform average over the Clifford group modulo phase. -/
theorem lemma_7 (n : ℕ) (hn : 1 ≤ n) :
    (∀ v u : PauliLabel n, v ≠ 0 →
      cliffTwirl3 n ((W v ⊗ₖ W v) ⊗ₖ W u) =
        (if u = 0 then 1 / (((2 : ℂ) ^ n) ^ 2 - 1) else 0) •
          (((2 : ℂ) ^ n • swapOp (Basis n) - 1) ⊗ₖ (1 : Op n))) ∧
    (∀ u : PauliLabel n,
      cliffTwirl3 n (((1 : Op n) ⊗ₖ (1 : Op n)) ⊗ₖ W u) = if u = 0 then 1 else 0) := by sorry

end BrickworkShadows
