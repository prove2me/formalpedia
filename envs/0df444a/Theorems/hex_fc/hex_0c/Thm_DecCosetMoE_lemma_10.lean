-- Prove2me | Theorems.hex_fc.hex_0c.Thm_DecCosetMoE_lemma_10
-- name    : DecCosetMoE.lemma_10
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:10.570673+00:00
-- url     : https://prove2.me/theorems/fc0c9ab7-e25a-5426-8cb2-5461ad3231e2
-- title:
--   Lemma 10 (Decisional-Coset-MOE is the UI experiment of Coset-UE)
-- statement:
--   The Decisional-Coset-MOE experiment is equivalent to the unclonable-indistinguishable experiment of Coset-UE: (1) every triplet $(\Phi_A,\{B^{u,v}\},\{C^{u,v}\})$ wins Decisional-Coset-MOE with exactly the probability with which the same triplet, receiving the key $k=(u,v)$, wins the UI experiment for Coset-UE; (2) every admissible adversary against Coset-UE arises in this way from an admissible Decisional-Coset-MOE triplet.
--
--   Differences from the source:
--   - encoding: arbitrary finite-dimensional Hilbert spaces H_B, H_C → ℂ^{dB}, ℂ^{dC} for arbitrary dB, dC (index types Fin dB, Fin dC); reason: every finite-dimensional space is isomorphic to some ℂ^d; no instance changes
--   - reading: "the experiment is equivalent to" → equal winning probabilities for every common adversary, and every UE adversary extends to an MoE adversary; reason: this is the content of the proof (the joint distributions of (A, u, v, s, t, m) coincide)
--   - generalization: an equality for adversaries of the game → clause (1) holds for every triplet, admissible or not, and for every n (also n = 0); reason: both sides are the same finite average; validity is not used
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 10, p. 62

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

/-- **Lemma 10** (arXiv:2608.18841v2, Lemma 10, p. 62). The Decisional-Coset-MOE experiment is
equivalent to the unclonable-indistinguishable experiment (Definition 10) for Coset-UE: every
Decisional-Coset-MOE triplet `(Φ_A, {B^{u,v}}, {C^{u,v}})` wins with exactly the probability with
which the same triplet, receiving the key `k = (u, v)`, wins the unclonable-indistinguishable
experiment for Coset-UE; and every adversary against Coset-UE is obtained in this way from an
admissible Decisional-Coset-MOE triplet (extend its POVMs arbitrarily to pairs outside the key
space). -/
theorem lemma_10 (n : ℕ) :
    (∀ Adv : MoEAdv n, dcmoeWin Adv = uiWin (cosetUE n) Adv.toUE) ∧
    ∀ A' : UEAdv (CosetKey n) (F2V (2 * n)), A'.Valid →
      ∃ Adv : MoEAdv n, Adv.Valid ∧ Adv.toUE = A' := by sorry

end DecCosetMoE
