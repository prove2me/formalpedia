-- Prove2me | Theorems.hex_ea.hex_45.Thm_Kozyakin2026_lemma2
-- name    : Kozyakin2026.lemma2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:56:09.158793+00:00
-- url     : https://prove2.me/theorems/ea45b023-27d2-569d-b21e-a551df3e7010
-- title:
--   Lemma 2: $\mathcal A_*^{\mathbb N}(C)$ is closed
-- statement:
--   For finite sets $\mathcal A,\mathcal B$, any norm and every $C$, the set of sequences $\{A_i\}$ for which some $\{B_i\}$ gives $\|A_nB_n\cdots A_mB_m\|\le C$ for all $n\ge m\ge1$ is closed in the product topology.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), Lemma 2 (proof omitted in the paper)

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem lemma2 {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (h𝒜 : 𝒜.Finite) (hℬ : ℬ.Finite) (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (C : ℝ) :
    IsClosed (setANstar 𝒜 ℬ nrm C) := by sorry

end Kozyakin2026
