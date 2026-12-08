-- Prove2me | Theorems.hex_eb.hex_e2.Thm_AntisymEnt_lemma_14
-- name    : AntisymEnt.lemma_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:11.251956+00:00
-- url     : https://prove2.me/theorems/ebe29601-9919-51b6-9bae-55e6eacef191
-- title:
--   Lemma 14 — $\mathrm{Sym}^2(\wedge^2)\cong V_{[1111]}\oplus V_{[22]}$, $\wedge^2(\wedge^2)\cong V_{[211]}$ for $U(d)$, $d\ge3$, with their dimensions
-- statement:
--   Let $d\ge3$ and $W=\wedge^2\mathbb C^d\subset(\mathbb C^d)^{\otimes2}$, with $U(d)$ acting on $W\otimes W\subset(\mathbb C^d)^{\otimes4}$ by $g^{\otimes4}$. Then
--   $$\mathrm{Sym}^2(\wedge^2)\cong V_{[1111]}\oplus V_{[22]},\qquad\wedge^2(\wedge^2)\cong V_{[211]}$$
--   as representations of $U(d)$, decompositions into irreducible representations ($V_{[1111]}$ is $0$ for $d=3$), and
--   $$\dim\mathrm{Sym}^2(\wedge^2)=\tfrac{d(d-1)(d^2-d+2)}8,\quad\dim V_{[1111]}=\tfrac{d(d-1)(d-2)(d-3)}{24},\quad\dim V_{[22]}=\tfrac{(d+1)d^2(d-1)}{12},$$
--   $$\dim\wedge^2(\wedge^2)=\dim V_{[211]}=\tfrac{(d+1)d(d-1)(d-2)}8 .$$
--
--   Differences from the source:
--   - encoding: V_λ, the irreducible representation with Young diagram λ (p. 5) → the image of the Young symmetriser of the row-reading tableau of shape λ in (ℂ^d)^{⊗|λ|}, with g^{⊗|λ|}; reason: this is the paper's own construction of V_λ (p. 5); any standard tableau gives an isomorphic representation
--   - encoding: "Sym²(∧²) ≅ [1111] ⊕ [22]" as an abstract decomposition into irreducibles → Sym²(W) is the internal direct sum of two invariant subspaces, equivariantly isomorphic to V_[1111] and V_[22]; ∧²(W) is equivariantly isomorphic to V_[211]; V_[22], V_[211] and (when nonzero) V_[1111] are irreducible; reason: an internal direct sum with equivariant isomorphisms is the same statement as an isomorphism with the external direct sum
--   - reading: "decompose into irreducible representations" for d = 3 → for d = 3 the summand V_[1111] is 0 (clause d) and the irreducibility of V_[1111] is asserted only when it is nonzero; reason: the lemma itself notes dim V_[1111] = 0 for d = 3
--   - encoding: dimension formulas with division → equalities of rationals (finrank cast to ℚ); reason: avoids natural-number division and subtraction; same values
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 14, p. 18

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_b4.hex_9f.Def_AntisymEnt_RepTheory

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 14** (arXiv:0910.4151v5, p. 18). Let `d ≥ 3` and `W = ∧²ℂ^d`, with `U(d)` acting on
`W ⊗ W ⊂ (ℂ^d)^{⊗4}` by `g^{⊗4}`. (a) `Sym²(W)` is the internal direct sum of two invariant
subspaces isomorphic to `V_[1111]` and `V_[22]`; (b) `∧²(W)` is invariant and isomorphic to
`V_[211]`; the representations `V_[22]`, `V_[211]` and (when nonzero) `V_[1111]` are irreducible;
(c) `dim Sym²(W) = d(d−1)(d²−d+2)/8`, `dim V_[1111] = d(d−1)(d−2)(d−3)/24`,
`dim V_[22] = (d+1)d²(d−1)/12`, `dim ∧²(W) = dim V_[211] = (d+1)d(d−1)(d−2)/8`; (d) `V_[1111] = 0`
for `d = 3`. -/
theorem lemma_14 (d : ℕ) (hd : 3 ≤ d) :
    (∃ S₁ S₂ : Submodule ℂ ((Fin 4 → Fin d) → ℂ), S₁ ⊔ S₂ = sym2W d ∧ S₁ ⊓ S₂ = ⊥ ∧
      IsInvariant (UGroup d) (tensorAction 4 d) S₁ ∧ IsInvariant (UGroup d) (tensorAction 4 d) S₂ ∧
      RepIso (UGroup d) (tensorAction 4 d) S₁
        (tensorAction ([1, 1, 1, 1] : List ℕ).sum d) (youngSpace [1, 1, 1, 1] d) ∧
      RepIso (UGroup d) (tensorAction 4 d) S₂
        (tensorAction ([2, 2] : List ℕ).sum d) (youngSpace [2, 2] d)) ∧
    IsInvariant (UGroup d) (tensorAction 4 d) (alt2W d) ∧
    RepIso (UGroup d) (tensorAction 4 d) (alt2W d)
      (tensorAction ([2, 1, 1] : List ℕ).sum d) (youngSpace [2, 1, 1] d) ∧
    (youngSpace [1, 1, 1, 1] d ≠ ⊥ →
      IsIrreducible (UGroup d) (tensorAction ([1, 1, 1, 1] : List ℕ).sum d)
        (youngSpace [1, 1, 1, 1] d)) ∧
    IsIrreducible (UGroup d) (tensorAction ([2, 2] : List ℕ).sum d) (youngSpace [2, 2] d) ∧
    IsIrreducible (UGroup d) (tensorAction ([2, 1, 1] : List ℕ).sum d) (youngSpace [2, 1, 1] d) ∧
    (Module.finrank ℂ (sym2W d) : ℚ) = (d : ℚ) * ((d : ℚ) - 1) * ((d : ℚ) ^ 2 - d + 2) / 8 ∧
    (Module.finrank ℂ (youngSpace [1, 1, 1, 1] d) : ℚ) =
      (d : ℚ) * ((d : ℚ) - 1) * ((d : ℚ) - 2) * ((d : ℚ) - 3) / 24 ∧
    (Module.finrank ℂ (youngSpace [2, 2] d) : ℚ) = ((d : ℚ) + 1) * (d : ℚ) ^ 2 * ((d : ℚ) - 1) / 12 ∧
    (Module.finrank ℂ (alt2W d) : ℚ) = ((d : ℚ) + 1) * (d : ℚ) * ((d : ℚ) - 1) * ((d : ℚ) - 2) / 8 ∧
    (Module.finrank ℂ (youngSpace [2, 1, 1] d) : ℚ) =
      ((d : ℚ) + 1) * (d : ℚ) * ((d : ℚ) - 1) * ((d : ℚ) - 2) / 8 ∧
    (d = 3 → youngSpace [1, 1, 1, 1] d = ⊥) := by sorry

end AntisymEnt
