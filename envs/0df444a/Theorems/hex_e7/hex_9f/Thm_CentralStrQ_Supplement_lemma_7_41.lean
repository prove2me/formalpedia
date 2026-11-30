-- Prove2me | Theorems.hex_e7.hex_9f.Thm_CentralStrQ_Supplement_lemma_7_41
-- name    : CentralStrQ.Supplement.lemma_7_41
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:17:08.875314+00:00
-- url     : https://prove2.me/theorems/e79fe147-1bab-5cef-8b2b-8350012dd9d5
-- title:
--   Lemma 7.41 — $\mathrm{SA}_T[i]=n+1-\mathrm{LCP}_{T'}[2i+1]$ for $T'=T^+\cdot0\cdot T^+$
-- statement:
--   Let $\sigma,n\in\mathbb Z_{\ge 2}$ satisfy $\sigma\le n$, and let $T\in[0\,.\,.\,\sigma)^n$. Denote $T^+=\mathrm{increase}_1(T)$, the string obtained from $T$ by adding $1$ to every symbol (Definition 4.8), and
--   $$T' = T^+\cdot 0\cdot T^+\in[0\,.\,.\,\sigma+1)^{2n+1}.$$
--   Then, for every $i\in[1\,.\,.\,n]$,
--   $$\mathrm{SA}_T[i] = n+1-\mathrm{LCP}_{T'}[2i+1].$$
--
--   Here $\mathrm{SA}_T$ is the suffix array of $T$ (Definition 3.11): $\mathrm{SA}_T[i]$ is the starting position of the $i$-th lexicographically smallest nonempty suffix of $T$; and $\mathrm{LCP}_{T'}$ is the LCP array of $T'$ (Definition 3.13): $\mathrm{LCP}_{T'}[1]=0$ and, for $i>1$, $\mathrm{LCP}_{T'}[i]$ is the length of the longest common prefix of the suffixes of $T'$ starting at $\mathrm{SA}_{T'}[i-1]$ and $\mathrm{SA}_{T'}[i]$.
--
--   In other words, the suffix array of any text can be read off from the LCP array of a text over an alphabet larger by one and of length $2n+1$.
--
--   **Formalization Note.** Strings are lists of natural numbers with 1-based positions; $T\in[0\,.\,.\,\sigma)^n$ means $|T|=n$ and every symbol is $<\sigma$. The arrays are the published platform definitions (`SA`, `LCP`, `increase`). The identity is stated over $\mathbb Z$.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 7.41, p.136 (PDF p.137)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 7.41, p.136 (PDF p.137): "Let σ, n ∈ Z≥2 satisfy σ ≤ n, and let T ∈ [0..σ)^n. Denote T⁺ = increase₁(T) and T′ = T⁺·0·T⁺ ∈ [0..σ+1)^{2n+1} (Definition 4.8). Then, for every i ∈ [1..n], it holds SA_T[i] = n + 1 − LCP_{T′}[2i+1]."

**Formalization Note.** Strings are `List ℕ`, `T ∈ [0..σ)^n` is `T.length = n ∧ IsStr σ T`, positions are 1-based. `increase 1 T` is the published `increase` (Definition 4.8), and `SA`, `LCP` are the published suffix and LCP arrays (Definitions 3.11 and 3.13). The equality is stated over `ℤ`. -/
theorem lemma_7_41 (σ n : ℕ) (hσ : 2 ≤ σ) (hn : 2 ≤ n) (hσn : σ ≤ n) (T : List ℕ) (hT : T.length = n)
    (hTs : IsStr σ T) :
    ∀ i : ℕ, 1 ≤ i → i ≤ n →
      (SA T i : ℤ) = n + 1 - LCP (increase 1 T ++ [0] ++ increase 1 T) (2 * i + 1) := by sorry

end CentralStrQ.Supplement
