-- Prove2me | Theorems.hex_ec.hex_54.Thm_FoundationsML_ModelSelection_least_index_spec_nested
-- name    : FoundationsML.ModelSelection.least_index_spec_nested
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:08.755119+00:00
-- url     : https://prove2.me/theorems/ec548071-620a-4430-9e07-df1136b8ffdf
-- title:
--   Least index $k(h)$ in a nested family: attained, minimal, upward closed
-- statement:
--   Basic properties of the least index of a hypothesis in a nested family.
--
--   Let $(H_k)_{k\ge1}$ be a nested family of hypothesis sets, $H_k\subseteq H_{k+1}$ for every $k\ge1$, and let $h\in\bigcup_{k\ge1}H_k$. Write $k(h)=\min\{k\ge1:h\in H_k\}$, the index used in the SRM penalty. Then:
--
--   1. $k(h)\ge1$ and $h\in H_{k(h)}$;
--   2. $k(h)\le k$ for every $k\ge1$ with $h\in H_k$;
--   3. $h\in H_j$ for every $j\ge k(h)$.
--
--   In Section 4.3 the SRM penalty of $h$ is $\mathfrak R_m(H_{k(h)})+\sqrt{\log k(h)/m}$, computed at the smallest class containing $h$. These properties make $k(h)$ well defined, attained, and minimal. Nestedness shows that $h$ stays available in every larger class.
--
--   **Formalization Note.** $k(h)$ is the platform definition `LeastIndex`, the natural-number infimum of $\{k:1\le k,\ h\in H_k\}$; nonemptiness of that set is the hypothesis `hh`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, p. 66 (definition of k(h) for nested hypothesis sets)

import Mathlib
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

namespace FoundationsML.ModelSelection

/-- Basic properties of the least index `k(h) = min{k ≥ 1 : h ∈ H_k}` of a hypothesis in the union
of a nested family (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, Section 4.3, p. 66): `k(h) ≥ 1`, `h ∈ H_{k(h)}`, `k(h)` is minimal, and `h ∈ H_j` for every
`j ≥ k(h)`. -/
theorem least_index_spec_nested {X Y : Type*} (Hk : ℕ → Set (X → Y))
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (h : X → Y) (hh : ∃ k, 1 ≤ k ∧ h ∈ Hk k) :
    1 ≤ LeastIndex Hk h ∧ h ∈ Hk (LeastIndex Hk h) ∧
    (∀ k, 1 ≤ k → h ∈ Hk k → LeastIndex Hk h ≤ k) ∧
    (∀ j, LeastIndex Hk h ≤ j → h ∈ Hk j) := by sorry

end FoundationsML.ModelSelection
