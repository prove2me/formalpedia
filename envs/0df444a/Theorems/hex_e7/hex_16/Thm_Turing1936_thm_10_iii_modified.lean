-- Prove2me | Theorems.hex_e7.hex_16.Thm_Turing1936_thm_10_iii_modified
-- name    : Turing1936.thm_10_iii_modified
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:30.214011+00:00
-- url     : https://prove2.me/theorems/e716293a-a775-5d18-a3d7-a4081f5fefc6
-- title:
--   §10 modified form of theorem (iii) — a uniform family γₙ computed from n letters F has a computable diagonal
-- statement:
--   Let $\mathcal N$ be a machine which, started in its initial m-configuration on a tape bearing $e\,e$ followed by $n$ letters $F$ on F-squares, computes an (infinite) sequence $\gamma_n$, for every $n$. If $\varphi_n(m)$ is the $m$-th figure of $\gamma_n$, the sequence $\beta$ whose $n$-th figure is $\varphi_n(n)$ is computable.
--
--   Differences from the source:
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
--   - reading: 'starting with a tape bearing on it ee followed by a sequence of any number of letters F on F-squares and in the m-configuration b' → lettersTape: e on squares 0 and 1, F on squares 2, 4, …, 2n; started in q₁ on square 0; reason: §5 names the initial m-configuration q₁; the start square is not stated for 𝒩, and a machine can move to any fixed square first
--   - reading: 'will compute a sequence γₙ' → 𝒩 started on the n-th tape prints infinitely many figures forming γₙ, for every n ≥ 0; reason: 'compute' as in §2 (circle-free)
--   - encoding: n-th figure of a sequence, n = 1, 2, … → Lean index k = n − 1 of a sequence ℕ → Bool (true is the figure 1); reason: index shift only
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, §10 modified form of theorem (iii), p. 258

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# Turing (1936/37): `Turing1936.thm_10_iii_modified`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- §10, modified form of theorem (iii) (p. 258): suppose a machine `𝒩`, started in its initial
m-configuration on a tape bearing `e e` followed by any number `n` of letters `F` on F-squares,
computes a sequence `γₙ` depending on `n`. If `φₙ(m)` is the `m`-th figure of `γₙ`, the sequence
`β` whose `n`-th figure is `φₙ(n)` is computable. (Lean index `k` is the figure `n = k + 1`.) -/
theorem thm_10_iii_modified (N : Machine) (γ : ℕ → ℕ → Bool)
    (hN : ∀ n : ℕ,
      N.ComputesFrom (Config.start (lettersTape (List.replicate n Letter.F))) (γ n)) :
    ComputableSeq (fun k : ℕ => γ (k + 1) k) := by sorry

end Turing1936
