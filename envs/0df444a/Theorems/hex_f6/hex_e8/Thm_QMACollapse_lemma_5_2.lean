-- Prove2me | Theorems.hex_f6.hex_e8.Thm_QMACollapse_lemma_5_2
-- name    : QMACollapse.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:06.875479+00:00
-- url     : https://prove2.me/theorems/f6e88e35-7f09-5a0a-a70f-c8507d3b93c9
-- title:
--   Lemma 5.2: honest correctness of the glued protocol: the server holds ⊗_t|ψ_{Y_{t,0},Y_{t,1}}⟩, abort probability ≤ λ(log T)2^{−n} = negl
-- statement:
--   When both parties are honest, except with negligible probability, at the end of the glued protocol the server holds $\bigotimes_{t}|\psi_{Y_{t,0},Y_{t,1}}\rangle$ and the client holds $\{Y_{t,0},Y_{t,1}\}_t$, with $Y$ of Eq. (8). Precisely:
--   1. for all claws (the strings $y^{(i)}_{\pi_i(t),b}$) and all measurement outcomes $e_{i,t}$, the CNOTs and measurements of step (iii) map $\bigotimes_t\bigotimes_i|\psi_{y^{(i)}_{\pi_i(t),0},y^{(i)}_{\pi_i(t),1}}\rangle$ to $2^{-LT/2}\bigotimes_t|\psi_{Y_{t,0},Y_{t,1}}\rangle$ ($L+1$ copies, $T=2^\tau$; so every outcome has probability $2^{-LT}$ and the client, which knows the strings and the reported $e$, computes the same $Y$);
--   2. with $L$ copies the honest abort probability is at most $L(\log T)2^{-n}$;
--   3. with $\lambda$ copies, $n=\lambda$ and $T=\mathrm{poly}(\lambda)$ it is negligible.
--
--   Differences from the source:
--   - generalization: except with negligible probability → the explicit abort bound L(log T)2^{−n} (from the proof) and its negligibility, and the exact post-measurement state for every outcome; reason: the printed claim follows; the bound is the one the proof derives
--   - encoding: the server holds ⊗_t |ψ_{Y_{t,0},Y_{t,1}}⟩ (up to an irrelevant global phase) → the unnormalized post-measurement state equals 2^{−LT/2} ⊗_t |ψ_{Y_{t,0},Y_{t,1}}⟩ for every outcome; the permutation is folded into the claw strings a, b; reason: same state after normalization
--   - encoding: λ copies → L + 1 copies in clause 1 (copy 0 carries the control qubit), L copies in clauses 2–3; reason: indexing only
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Lemma 5.2, p. 19 (proof p. 19–20)

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Lemma 5.2** (p. 19). When both parties are honest, except with negligible probability, at the
end of the glued protocol the server holds `⊗_t |ψ_{Y_{t,0}, Y_{t,1}}⟩` and the client holds
`{Y_{t,0}, Y_{t,1}}_t` (Eq. (8)). Stated as: (1) for all claws `y^{(i)}_{π_i(t),b}` (`a`, `b`) and all
measurement outcomes `e`, the `CNOT`s and measurements of step (iii) map `⊗_t ⊗_i` of the claws to
`2^{-L T/2} ⊗_t |ψ_{Y_{t,0}, Y_{t,1}}⟩` with `Y` of Eq. (8) (each outcome has probability
`2^{-L}` per `t`, and the client computes the same `Y` from the reported `e`); (2) the honest
abort probability is at most `L (log T) 2^{−n}` for `L` copies; (3) with `L = n = λ` copies and
`T = 2^τ = poly(λ)` it is negligible. -/
theorem lemma_5_2 :
    (∀ (τ n L : ℕ) (a b : Fin (L + 1) → Basis τ → Basis n) (e : Basis τ → Fin (L + 1) → Bool),
      glue e (clawsBeforeGluing a b) =
        (((Real.sqrt 2 : ℝ) : ℂ) ^ (L * 2 ^ τ))⁻¹ • gluedClaws a b e) ∧
    (∀ lam τ n L : ℕ, gluedHonestAbort lam τ n L ≤ (L : ℝ) * τ * (2 : ℝ) ^ (-(n : ℤ))) ∧
    (∀ τ : ℕ → ℕ, PolyBound (fun lam => 2 ^ τ lam) →
      Negligible fun lam => gluedHonestAbort lam (τ lam) lam lam) := by sorry

end QMACollapse
