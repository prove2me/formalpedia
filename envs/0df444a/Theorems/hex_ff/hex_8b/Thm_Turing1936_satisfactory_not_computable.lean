-- Prove2me | Theorems.hex_ff.hex_8b.Thm_Turing1936_satisfactory_not_computable
-- name    : Turing1936.satisfactory_not_computable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:24.355909+00:00
-- url     : https://prove2.me/theorems/ff8baea2-a0d7-5c24-8508-360092552062
-- title:
--   The sequence of satisfactory numbers (§9 II) — it is not computable
-- statement:
--   The sequence $\delta$ whose $n$-th figure ($n=1,2,\dots$) is $1$ or $0$ according as $n$ is or is not satisfactory is not a computable sequence.
--
--   Differences from the source:
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
--   - encoding: δ with n-th figure 1 iff n satisfactory, n = 1, 2, … → no computable δ : ℕ → Bool with δ k = true ↔ Satisfactory (k + 1); reason: index shift only; stated as a property of δ to avoid a decidability instance
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, The sequence of satisfactory numbers is not computable (§9 II), p. 253

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# Turing (1936/37): `Turing1936.satisfactory_not_computable`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- The sequence of satisfactory numbers is not computable (§9 II, p. 253): the sequence `δ` whose
`n`-th figure (`n = 1, 2, …`) is `1` or `0` according as `n` is or is not satisfactory is not a
computable sequence. (Lean index `k` is the figure `n = k + 1`.) -/
theorem satisfactory_not_computable :
    ¬ ∃ δ : ℕ → Bool, ComputableSeq δ ∧ ∀ k : ℕ, (δ k = true ↔ Satisfactory (k + 1)) := by sorry

end Turing1936
