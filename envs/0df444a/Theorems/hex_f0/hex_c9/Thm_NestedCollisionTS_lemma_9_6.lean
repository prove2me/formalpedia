-- Prove2me | Theorems.hex_f0.hex_c9.Thm_NestedCollisionTS_lemma_9_6
-- name    : NestedCollisionTS.lemma_9_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:16:51.281965+00:00
-- url     : https://prove2.me/theorems/f0c90473-9a8f-5f92-8d26-60dca97bb10a
-- title:
--   Lemma 9.6 — quantum union bound over an L-slicing: K_{y_H}(ℬ) ≤ L²·M^ℓ·p_e
-- statement:
--   **Lemma 9.6** (arXiv:2602.23763v3, p. 59; quantum union bound on the random sample game). Fix any sequence $\{y_H\}$. Let $\mathcal B$ be any algorithm with $H$-queries and $\mathsf{HaO}$ queries to a one-bit oracle $g$, and let $(\mathcal B_1,\dots,\mathcal B_L)$ be an $L$-slicing of $\mathcal B$. Assume that for every $t$ the non-uniform algorithm $\mathcal B_t$ is $p_e$-bounded flipping, with as advice the state left by $\mathcal B_1,\dots,\mathcal B_{t-1}$. Then $K_{\{y_H\}}(\mathcal B)\le L^2\cdot M^\ell\cdot p_e$.
--
--   Differences from the source:
--   - reading: Y_H = "the set of ℓ-tuples with sum y_H" (Definition 9.2, Figure 10); Figure 4 step 5(b) requires "valid and has sum y_H" → Y_H = valid ℓ-tuples with H-sum y_H everywhere; reason: Claim 9.5 equates the two games, so one set must be used; valid tuples are the objects of Definition 6.1 and of Figure 4
--   - encoding: slices act on XUW and their own ancilla A_t; the advice of ℬ_t is the reduced state of XUW (pp. 57, 59) → programs of channels and queries on Q; the advice of slice t is the state of Q after the earlier slices with H, g fixed and HaO as the phase oracle of g; reason: a unitary on XUW ⊗ A_t with fresh A_t is a channel on XUW; HaO on |ĝ⟩ is the phase kick-back (−1)^{u·g(x)} (p. 55)
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 9.6, p. 59

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice
import Definitions.hex_64.hex_57.Def_NestedCollisionTS_Capacity

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 9.6** (arXiv:2602.23763v3, p. 59; quantum union bound on the random sample game). For
any sequence `{y_H}`, let `ℬ` be an arbitrary (uniform) algorithm with `H`-queries and `HaO`
queries to a one-bit oracle `g`, and let `(ℬ₁, …, ℬ_L)` be an `L`-slicing of `ℬ`. If for every
`t = 1, …, L` the non-uniform algorithm `ℬ_t` (with the advice left by `ℬ₁, …, ℬ_{t-1}`) is
`p_e`-bounded flipping, then the sum-`{y_H}` `ℓ`-tuple capacity of `ℬ` is bounded:
`K_{y_H}(ℬ) ≤ L² · M^ℓ · p_e`. -/
theorem lemma_9_6 {M l n : ℕ} (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n))
    (B : USpaceAlg M l n 1) (L : ℕ) (segs : Fin L → List (QStep B.Q M l n 1))
    (hslice : IsSlicing B.prog segs) (pe : ℝ)
    (hflip : ∀ t : Fin L, PeBoundedFlipping (segs t) (sliceAdvice B.q0 segs t) pe) :
    capacity yH B.q0 B.prog ≤ (L : ℝ) ^ 2 * (M : ℝ) ^ l * pe := by sorry

end NestedCollisionTS
