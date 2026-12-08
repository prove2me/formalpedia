-- Prove2me | Theorems.hex_de.hex_5a.Thm_KurodaLBA_remark_p209
-- name    : KurodaLBA.remark_p209
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:54.980968+00:00
-- url     : https://prove2.me/theorems/de5a22df-d486-55b0-8a7e-16f5fca58ed8
-- title:
--   Remark (Section 0, p. 209): Theorem 0.4 holds for nondeterministic linear-bounded automata (corrected: 'Theorem 0.3' read as 0.4; nonempty accepted strings)
-- statement:
--   For every (possibly nondeterministic) linear-bounded automaton $M$ over a finite vocabulary $V$, the set of nonempty strings accepted by $M$ is a context-sensitive language over $V$. This is Landweber's Theorem 0.4 (p. 208) extended to nondeterministic automata.
--
--   Differences from the source:
--   - correction: 'Landweber's proof of Theorem 0.3 does not depend on determinacy' → the remark is about Theorem 0.4; reason: typo: Landweber (1963) proved Theorem 0.4 (p. 208, 'Recently, Landweber (1963) showed the following: Theorem 0.4'); Theorem 0.3 is the Turing-machine characterization (Davis 1958) and the sentence's conclusion is 'Theorem 0.4 remains valid'; the Lean claim is Theorem 0.4 for nondeterministic automata
--   - correction: the language accepted by M is a context-sensitive language → the nonempty strings of the language accepted by M (the language accepted by M \ {[]}) form a context-sensitive language; reason: boundary repair at the empty string I: a context-sensitive rule has ω ≠ I (p. 208), so no context-sensitive language contains I (footnote 1, p. 207), while the marker-model automaton of p. 208 runs on every x ∈ V*, including the empty input ##; counterexample to the printed claim: an automaton that moves right in a final state on every symbol accepts (and has computations ending off the right end on) the empty input. Excluded case: only the empty string itself.
--   - reading: multivalued behavior function μ (p. 209); deterministic = Myhill's function μ : V′ × Σ → V′ × Σ × {−1, 0, 1} (p. 208) → μ a s is a nonempty set of moves; deterministic means μ a s is a singleton; reason: a multivalued function is defined at every argument (Myhill's deterministic μ is total); a computation therefore ends only by leaving the tape, as on p. 209
--   - encoding: boundary symbol # ∉ V, V′ = V ∪ {#}, tape #x#, moves k ∈ {−1, 0, 1} → Option Γ with none = #, tape none :: map some x ++ [none], Dir with toInt ∈ {−1, 0, 1}; leaving the tape = moving to position −1 or |x| + 2; reason: Lean convention; same machines and computations
-- source:
--   Kuroda, Inform. Control 7 (1964), Remark (Section 0, p. 209): Landweber's theorem for nondeterministic automata, p. 209

import Mathlib
import Definitions.hex_88.hex_9b.Def_KurodaLBA_IsCSL
import Definitions.hex_1d.hex_43.Def_KurodaLBA_LBA

namespace KurodaLBA

/-- Remark (Section 0, p. 209), Kuroda, Inform. Control 7 (1964) — Landweber's Theorem 0.4 for
nondeterministic automata (corrected: the nonempty accepted strings): for every (possibly
nondeterministic) linear-bounded automaton `M`, the set of nonempty strings accepted by `M` is a
context-sensitive language. -/
theorem remark_p209 {Γ : Type} [Fintype Γ] (M : LBA Γ) :
    IsCSL (M.accepted \ {[]}) := by sorry

end KurodaLBA
