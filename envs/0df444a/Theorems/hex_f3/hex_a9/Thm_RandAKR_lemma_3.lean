-- Prove2me | Theorems.hex_f3.hex_a9.Thm_RandAKR_lemma_3
-- name    : RandAKR.lemma_3
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:18:54.529327+00:00
-- url     : https://prove2.me/theorems/f3a93233-20f9-52c1-aedd-baac5b35261a
-- title:
--   Lemma 3 — certificate nonpacking
-- statement:
--   Let $h:2^\Omega\to\{0,1\}$ be increasing, with dual $h^*(X)=1-h(\Omega\setminus X)$. Let $E$ and $Z$ be sets of coordinates with $h(E)=h^*(Z)=1$; that is, $E$ is a $1$-certificate and $Z$ is a $0$-certificate. Then for every permutation $\pi$ of the coordinates that preserves $h$,
--   $$E\cap\pi(Z)\neq\varnothing .$$
--
--   In graph terms, a positive graph for a monotone property and a positive graph for its dual never pack. Every packing contradiction in the paper uses this fact, which is due to Yao.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 4, Lemma 3

import Mathlib
import Definitions.hex_67.hex_22.Def_RandAKR_Query
import Definitions.hex_69.hex_c8.Def_RandAKR_Restriction

namespace RandAKR
theorem lemma_3 {Ω : Type} (h : Set Ω → Bool) (hmono : Monotone h) (E Z : Set Ω)
    (hE : h E = true) (hZ : dual h Z = true)
    (π : Equiv.Perm Ω) (hπ : ∀ X : Set Ω, h (π '' X) = h X) :
    (E ∩ π '' Z).Nonempty := by sorry
end RandAKR
