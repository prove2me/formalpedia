-- Prove2me | Theorems.hex_e5.hex_22.Thm_InfoCausalityGW_result_2
-- name    : InfoCausalityGW.result_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:41.033136+00:00
-- url     : https://prove2.me/theorems/e5228457-d212-5c04-9b7b-017524bba825
-- title:
--   Result 2 — insufficiency of single-copy IC
-- statement:
--   There is a set of correlations $S(3,2)$ (a convex set of non-signalling $(3,3,2,2)$ behaviours containing the local set) such that, restricted to a single copy of the behaviour, $S(3,2)\subseteq IC_\infty(3,2)$; furthermore there is $P^*\in S(3,2)$ with $P^*\notin Q_c(3,2)$ (6).
--
--   Differences from the source:
--   - reading: "a set of correlations S(3,2)" → a set S of non-signalling behaviours, convex and containing the local set L; reason: Sec. II's convention "a set S of nonlocal boxes (containing the local set)" and convexity of S(3,2) (Fig. 2, Sec. VI); without them the existential is trivial with S = {P*}
--   - reading: single-copy information causality → SatisfiesIC n (fun _ : Fin 1 => P) for every n: general single-copy protocols, correlated-input inequality (22), right side I(R, X, A : M'); reason: Sec. V works with the correlated-input inequality and "any single-copy protocol"; it implies the single-copy form of Eq. (2)
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - encoding: Q_c: tr(ρ A_{a|x} B_{b|y}) with a state ρ on one Hilbert space → a unit vector ψ in a complex Hilbert space H : Type, POVMs as positive operators summing to 1, commuting across parties; reason: a density operator is purified on H ⊗ ℓ² with the operators tensored by 1; same set
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Result 2, p. 4

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Result 2** (Insufficiency of single-copy IC; arXiv:2610.06604v1, p. 4). There is a convex set
`S` of `(3, 3, 2, 2)` non-signalling behaviours containing the local set such that every behaviour
of `S`, used as a single copy, satisfies information causality for every database length, and
some `P* ∈ S` lies outside `Q_c`. -/
theorem result_2 :
    ∃ S : Set (Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2)),
      (∀ P ∈ S, IsNonSignaling P) ∧ Convex ℝ S ∧ LocalSet ⊆ S ∧
      (∀ P ∈ S, ∀ n : ℕ, SatisfiesIC n (fun _ : Fin 1 => P)) ∧
      ∃ P ∈ S, P ∉ QuantumCommuting := by sorry

end InfoCausalityGW
