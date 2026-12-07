-- Prove2me | Theorems.hex_e4.hex_f9.Thm_TrapClifford_theorem_4_3
-- name    : TrapClifford.theorem_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:33.681839+00:00
-- url     : https://prove2.me/theorems/e4f908d4-ffd5-5ff0-af82-784837425ec0
-- title:
--   Theorem 4.3 — trapdoored Clifford authentication: perfect completeness and $(2^{-e}+\mathrm{negl}(n))$-soundness
-- statement:
--   Let $S$ be a trapdoored Clifford sampler as in Theorem 3.2: every output is a correct trapdoor, the signed tableau is computationally indistinguishable from $\mathrm{Unif}(\bar{\mathcal C}_n)$, and sampling time and gate count are polynomial. Let $e(n)$ be a polynomial-time computable tag length with $1\le e(n)\le n$, and $\ell=n-e$. For trapdoored Clifford authentication (Definition 4.2, $\varepsilon=2^{-e}$):
--
--   1. **Perfect completeness.** $\mathrm{Dec}_k\circ\mathrm{Enc}_k=\mathrm{id}_M$ for every key $k$.
--   2. **$(\varepsilon+\mathrm{negl}(n))$-soundness.** There is one negligible function $\mu$ with the following property. For every $n$, every side-information dimension and every attack channel $\Lambda$ on the ciphertext and side information, there are completely positive maps $\Phi_{\mathrm{acc}},\Phi_{\mathrm{rej}}$ whose sum is trace preserving, with
--   $$\tfrac12\bigl\|\mathbb E_k[(\mathrm{Dec}_k\otimes\mathrm{id}_E)\circ\Lambda\circ(\mathrm{Enc}_k\otimes\mathrm{id}_E)]-\mathcal I\bigr\|_\diamond\le2^{-e(n)}+\mu(n).$$
--
--   Soundness is information-theoretic: it holds against unbounded attacks, although the Clifford is only pseudorandom.
--
--   Differences from the source:
--   - generalization: under the pseudorandomness assumption of Theorem 3.2 (the distribution of Theorem 3.2) → every sampler with Theorem 3.2's correctness and pseudorandomness (IsTrapCliffDist) and polynomial sampling time and gate count; reason: Theorem 3.2's distributions are such samplers; the proof uses only pseudorandomness of the tableau and efficiency
--   - reading: n = ℓ + e, ε = 2^{−e}, e ≥ 1 → a tag length e(n) with 1 ≤ e(n) ≤ n computable in polynomial time; ℓ = n − e(n); reason: the reduction's distinguisher must know e(n)
--   - reading: is a QAS (QPT algorithms KeyGen, Enc, Dec) → the scheme is built from the sampler's circuits, whose polynomial bounds are hypotheses; the statement asserts completeness and soundness; reason: efficiency of the scheme is by construction (p. 22, after Definition 4.2)
--   - generalization: Dec_k ∘ Enc_k = id_M for every key k → for every signed tableau τ, Pauli label and permutation; reason: every key is such a triple
--   - encoding: completely positive maps, attack channels, ‖·‖_⋄ → finite Kraus families (attacks: WildeQIT.QChannel on any finite side-information dimension); the half diamond norm as a bound over all reference dimensions and density operators; reason: Kraus form represents every CP map of finite dimension
--   - encoding: Dec outputs a message or ⊥ → output space indexed by Option (message basis), none = |⊥⟩; reason: the paper's M ⊕ |⊥⟩
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 22, Theorem 4.3

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_de.hex_3b.Def_TrapClifford_Clifford_Basic
import Definitions.hex_11.hex_42.Def_TrapClifford_Clifford_Trapdoored
import Definitions.hex_93.hex_e7.Def_TrapClifford_Auth_QAS
import Definitions.hex_ce.hex_cc.Def_TrapClifford_Reduce_Defs

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Theorem 4.3** (Hhan–Lee, arXiv:2610.01848v1, p. 22). Under the pseudorandomness assumption
of Theorem 3.2, trapdoored Clifford authentication (Definition 4.2, `n = ℓ + e`, `ε = 2^{−e}`,
`e ≥ 1`) is a QAS with perfect completeness and `(ε + negl(n))`-soundness. Formally: for every
trapdoored Clifford sampler `S` whose signed-tableau marginal is pseudorandom (Theorem 3.2's
conclusion; polynomial sampling time and gate count) and every polynomial-time computable tag
length `1 ≤ e(n) ≤ n`, (1) `Dec_k ∘ Enc_k = id` for every key, and (2) there is one negligible
`μ` such that for every `n`, every side-information dimension and every attack channel `Λ` there
are CP maps `Φ_acc, Φ_rej` (sum trace preserving) with
`½‖E_k[(Dec_k ⊗ id_E) ∘ Λ ∘ (Enc_k ⊗ id_E)] − I‖_⋄ ≤ 2^{−e(n)} + μ(n)`. -/
theorem theorem_4_3 (S : Machine) (hS : IsTrapCliffDist false S)
    (hpoly : ∃ k : ℕ, CliffSamplableIn S (fun n => ((n : ℝ) + 2) ^ k) ∧
      QAppEfficientIn S 0 (fun n => ((n : ℝ) + 2) ^ k))
    (e : ℕ → ℕ) (he : PolyTimeNat e) (he₁ : ∀ n, 1 ≤ e n ∧ e n ≤ n) :
    (∀ (ℓ e' : ℕ) (τ : SignedTableau (ℓ + e')) (v : PauliLabel (ℓ + e'))
        (π : Equiv.Perm (Fin (ℓ + e'))), AuthComplete (ℓ := ℓ) (e := e') (keyUnitary τ v π)) ∧
    ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧
      ∀ (n dE : ℕ) (Λ : WildeQIT.QChannel ((Fin (n - e n + e n) → Bool) × Fin dE)
          ((Fin (n - e n + e n) → Bool) × Fin dE)),
        AuthSoundAgainst S (n - e n) (e n) dE Λ ((2 : ℝ) ^ (-(e n : ℝ)) + μ n) := by sorry

end TrapClifford
