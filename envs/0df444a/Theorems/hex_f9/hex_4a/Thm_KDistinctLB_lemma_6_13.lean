-- Prove2me | Theorems.hex_f9.hex_4a.Thm_KDistinctLB_lemma_6_13
-- name    : KDistinctLB.lemma_6_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:28.080882+00:00
-- url     : https://prove2.me/theorems/f94af647-0df5-5728-ab00-118a01913277
-- title:
--   Lemma 6.13 — refined query gain bound
-- statement:
--   For any collection $M$ of highlighted partitions with a positive distribution (relaxed setting, knowledge system of Definition 6.1), every algorithm and every $t$,
--   $$\|\Upsilon^+\psi_{t+1}\|^2-\|\Upsilon^+\psi_t\|^2\le2\|\Xi\Upsilon^+\psi'_t\|\bigl(\|\Psi^\partial\psi'_t\|+\|\Psi^\partial\psi_{t+1}\|\bigr)+\bigl(\|\Psi^\partial\psi'_t\|+\|\Psi^\partial\psi_{t+1}\|\bigr)^2 .$$
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
--   - generalization: a probability distribution on M → positive weights p_μ (not necessarily summing to 1); reason: the proof does not use the normalisation
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 42, Lemma 6.13

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

namespace KDistinctLB

/-- **Lemma 6.13** (Refined Query Gain Bound; arXiv:2604.05133v2, p. 42). For any collection of
highlighted partitions with a positive distribution:
`‖Υ⁺ψ_{t+1}‖² − ‖Υ⁺ψ_t‖² ≤ 2‖ΞΥ⁺ψ'_t‖(‖Ψ^∂ψ'_t‖ + ‖Ψ^∂ψ_{t+1}‖) + (‖Ψ^∂ψ'_t‖ + ‖Ψ^∂ψ_{t+1}‖)²`. -/
theorem lemma_6_13 {n q : ℕ} [NeZero q] (Mc : Finset (HPart n))
    (hMc : ∀ μ ∈ Mc, IsHighlighted μ) (pM : Mc → ℝ) (hpos : ∀ μ, 0 < pM μ)
    {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R] (A : QueryAlg n q W R) (t : ℕ) :
    ‖app (liftA ((hlProblem (q := q) Mc pM).knowOp (hlKS Mc))) (A.psi (t + 1))‖ ^ 2 -
        ‖app (liftA ((hlProblem (q := q) Mc pM).knowOp (hlKS Mc))) (A.psi t)‖ ^ 2 ≤
      2 * ‖app (Xi (q := q) Mc W)
            (app (liftA ((hlProblem (q := q) Mc pM).knowOp (hlKS Mc))) (A.psi' t))‖ *
          (‖app ((hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc)) (A.psi' t)‖ +
            ‖app ((hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc)) (A.psi (t + 1))‖) +
        (‖app ((hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc)) (A.psi' t)‖ +
            ‖app ((hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc)) (A.psi (t + 1))‖) ^ 2 := by sorry

end KDistinctLB
