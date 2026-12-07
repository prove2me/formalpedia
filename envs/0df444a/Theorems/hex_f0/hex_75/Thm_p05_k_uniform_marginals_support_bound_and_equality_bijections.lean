-- Prove2me | Theorems.hex_f0.hex_75.Thm_p05_k_uniform_marginals_support_bound_and_equality_bijections
-- name    : p05_k_uniform_marginals_support_bound_and_equality_bijections
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T16:26:32.578915+00:00
-- url     : https://prove2.me/theorems/f075e4f4-8989-5412-89a8-dc1e28d60bcf
-- title:
--   Support bound for uniformly distributed k-coordinate marginals
-- statement:
--   For a finite probability distribution on N Boolean coordinates, if every selection of k distinct coordinates is jointly uniform and N ≥ k ≥ 2, then at least 2^k outcomes have positive probability. When there are exactly 2^k supported outcomes, every projection onto k distinct coordinates maps the support bijectively onto the k-bit strings, and all supported outcomes have equal probability 2^(-k). This result does not classify the possible values of N or the support's parity structure, and does not assert a block-parity total-variation counterexample.
-- source:
--   Scoped formalization of research item P05-A (event P05:v3:20261206T125900Z:01). This is a finite-distribution structural subresult; it is distinct from the registered result named ‘Minimum support for uniform genuine P6 stage marginals’, which concerns selected stage marginals rather than arbitrary k-dimensional distributions.

import Definitions.hex_f4.hex_8d.Def_P05UniformSupport

theorem p05_k_uniform_marginals_support_bound_and_equality_bijections {N k : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) (p : P05UniformSupport.BitString N → ℝ) (hp : P05UniformSupport.IsPMF p) (hu : P05UniformSupport.KUniform (N := N) (k := k) p) : (2 ^ k ≤ (P05UniformSupport.supportPoints p).card) ∧ ((P05UniformSupport.supportPoints p).card = 2 ^ k → (∀ e : Fin k → Fin N, Function.Injective e → Function.Bijective (fun x : {x // p x ≠ 0} => fun i => x.1 (e i))) ∧ (∀ x : {x // p x ≠ 0}, p x.1 = 1 / (2 ^ k : ℝ))) := by sorry
