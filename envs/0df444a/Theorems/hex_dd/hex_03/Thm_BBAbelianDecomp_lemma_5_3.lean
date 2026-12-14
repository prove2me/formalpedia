-- Prove2me | Theorems.hex_dd.hex_03.Thm_BBAbelianDecomp_lemma_5_3
-- name    : BBAbelianDecomp.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:56.149797+00:00
-- url     : https://prove2.me/theorems/dd038a08-862c-53b1-ba39-b2be9a791217
-- title:
--   Lemma 5.3 — $L$ has full rank with $[\mathbb Z^m:L]=|\langle h,w\rangle|\le2^n$, and $\mathcal G/P\cong\mathrm{im}\,\Psi$ is finite
-- statement:
--   Fix the setup of Section 5.1 with $|G|\le2^n$. Let $\mathcal G=H^-\times\mathbb Z^m$, $P=\ker\Psi$, and $L=\{t\in\mathbb Z^m:(0,t)\in P\}$. Then $L=\ker\Phi$, $L$ is a full-rank sublattice of $\mathbb Z^m$, and
--   $$[\mathbb Z^m:L]=|\mathrm{im}\,\Phi|=|\langle h_1,\dots,h_d,w_1,\dots,w_b\rangle|\le|G|\le2^n.$$
--   Moreover $\mathcal G/P\cong\mathrm{im}\,\Psi\le G$, so $\mathcal G/P$ is a finite Abelian group.
--
--   The lemma makes $P^\perp$ a finite group, so that the uniform law on $P^\perp$ used in Lemmas 5.4 to 5.7 is defined.
--
--   **Formalization Note** $\Psi$ is shown to be a homomorphism (the conclusion asserts one agreeing with $\Psi$), and the isomorphism is the First Isomorphism Theorem for it.
--
--   Differences from the source:
--   - generalization: the Section 5.1 setup: coefficients α_{j,i}, β_{j,l} ∈ [0, 2^{2n}) and the threshold N_i ≤ B < M_i → arbitrary integer coefficients and arbitrary valid decompositions H_k = H^− ⊕ H^+ (no threshold); reason: the lemma does not use the range of the coefficients or the threshold; the source setup is a special case
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Lemma 5.3, p. 40 (PDF 40)

import Mathlib
import Definitions.hex_30.hex_d1.Def_BBAbelianDecomp_Extension

namespace BBAbelianDecomp

/-- arXiv:2609.36480v2, Lemma 5.3, p. 40 (PDF 40). In the extension setup of Section 5.1 with
`|G| ≤ 2^n`, let `𝒢 = H^− × ℤ^m`, `P = ker Ψ` and `L = {t ∈ ℤ^m : (0, t) ∈ P}`. Then `L = ker Φ`, `L`
is a full-rank sublattice of `ℤ^m` with `[ℤ^m : L] = |im Φ| = |⟨h_1, …, h_d, w_1, …, w_b⟩| ≤ |G| ≤ 2^n`,
and `𝒢/P ≅ im Ψ ≤ G` (`Ψ` is a homomorphism), so `𝒢/P` is a finite Abelian group. -/
theorem lemma_5_3 (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) (hG : Nat.card G ≤ 2 ^ n)
    (S : ExtSetup G) (hS : S.Valid) :
    {t | ((0 : S.Cyc), t) ∈ S.P} = (S.L : Set (S.Idx → ℤ)) ∧ S.L.FiniteIndex ∧
      S.L.index = Nat.card S.Phi.range ∧
      Nat.card S.Phi.range = Nat.card (AddSubgroup.closure (Set.range S.h ∪ Set.range S.w)) ∧
      Nat.card (AddSubgroup.closure (Set.range S.h ∪ Set.range S.w)) ≤ Nat.card G ∧
      Nat.card G ≤ 2 ^ n ∧
      ∃ Ψh : (S.Cyc × (S.Idx → ℤ)) →+ G, (∀ p, Ψh p = S.Psi p.1 p.2) ∧
        Nonempty ((S.Cyc × (S.Idx → ℤ)) ⧸ Ψh.ker ≃+ Ψh.range) ∧
        Finite ((S.Cyc × (S.Idx → ℤ)) ⧸ Ψh.ker) := by sorry

end BBAbelianDecomp
