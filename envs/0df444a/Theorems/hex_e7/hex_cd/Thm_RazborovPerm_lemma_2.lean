-- Prove2me | Theorems.hex_e7.hex_cd.Thm_RazborovPerm_lemma_2
-- name    : RazborovPerm.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:46.301519+00:00
-- url     : https://prove2.me/theorems/e7cdf5a4-9339-519f-a280-398c8efcd27c
-- title:
--   Lemma 2 — an independent family of $\ge s!\,r^s$ sets of size $\le s$ contains $E_0,\dots,E_r$ with $\bigcup_{1\le i<j\le r}(E_i\cap E_j)\subsetneq E_0$
-- statement:
--   Let $r\ge2$ and $s\ge1$ be natural numbers and let $T$ be an independent finite family of sets such that $|E|\le s$ for all $E\in T$ and $|T|\ge s!\cdot r^s$. Then there exist $E_0,E_1,\dots,E_r\in T$ such that $\bigcup_{1\le i<j\le r}(E_i\cap E_j)\subsetneq E_0$.
--
--   Differences from the source:
--   - reading: r and s are not bounded in the statement (in Sec. 3 they are (20)–(21), which give s = 0 for m < 256) → hypotheses r ≥ 2 and s ≥ 1; reason: the proof fixes the range: 'let r ≥ 2 and s ≥ 1 be arbitrary natural numbers' (p. 489); the statement is false at s = 0 (T = {∅}) and at r = 1 (T = {∅}, s = 1)
--   - generalization: s, r from (20)–(21) and graphs T ⊆ B_n → arbitrary natural r ≥ 2, s ≥ 1 and finite sets over an arbitrary type α; reason: the proof is an induction on r + s over arbitrary r ≥ 2, s ≥ 1 and uses only set operations; α = Fin m × Fin m with s = s(m), r = r(m) (m ≥ 256) is the paper's case
--   - reading: 'a card T ≥ s!·r^s' → card T ≥ s!·r^s as a further hypothesis; reason: 'a' is a misprint for 'and'
--   - encoding: ⋃_{1≤i<j≤r}(E_i ∩ E_j) ⊂ E_0 (strict) → every element in some E_i ∩ E_j (1 ≤ i < j) lies in E_0, and some element of E_0 lies in no such E_i ∩ E_j; E_0, …, E_r are E 0, …, E r; reason: this is strict inclusion; E_0 may coincide with some E_i, as in the proof's case r = 2
-- source:
--   Razborov, Math. Notes 37 (1985), Lemma 2, p. 489

import Mathlib
import Definitions.hex_41.hex_94.Def_RazborovPerm_Permanent
import Definitions.hex_7e.hex_9c.Def_RazborovPerm_Random

set_option autoImplicit false

namespace RazborovPerm

/-- Lemma 2 (Razborov, Math. Notes 37 (1985), p. 489). Let `r ≥ 2`, `s ≥ 1` and let `T` be an
independent family of finite sets (graphs) with `card E ≤ s` for all `E ∈ T` and
`card T ≥ s! · r^s`. Then there are `E₀, E₁, …, E_r ∈ T` with
`⋃_{1 ≤ i < j ≤ r} (Eᵢ ∩ Eⱼ) ⊊ E₀`. Here `E₀` is `E 0` and `E₁, …, E_r` are `E 1, …, E r`. -/
theorem lemma_2 {α : Type*} [DecidableEq α] (r s : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (T : Finset (Finset α)) (hT : IsIndependent (T : Set (Finset α)))
    (hcard : ∀ E ∈ T, E.card ≤ s) (hT_card : s.factorial * r ^ s ≤ T.card) :
    ∃ E : Fin (r + 1) → Finset α, (∀ i, E i ∈ T) ∧
      (∀ e, (∃ i j : Fin (r + 1), 0 < i ∧ i < j ∧ e ∈ E i ∧ e ∈ E j) → e ∈ E 0) ∧
      ∃ e ∈ E 0, ¬ ∃ i j : Fin (r + 1), 0 < i ∧ i < j ∧ e ∈ E i ∧ e ∈ E j := by sorry

end RazborovPerm
