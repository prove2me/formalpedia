-- Prove2me | Theorems.hex_f9.hex_3f.Thm_StableFairRandom_lemma_3_3
-- name    : StableFairRandom.lemma_3_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:49:27.064194+00:00
-- url     : https://prove2.me/theorems/f93f846a-125c-517e-bd9d-6ec0cc07cb42
-- title:
--   Lemma 3.3 — non-satiation is detected by raising one coordinate's availability to q
-- statement:
--   Let $C:\mathbb R^A_+\to\mathbb R^A_+$ be a consistent and persistent choice function such that $C(x)\le q\mathbf 1$ for every $x\in\mathbb R^A_+$. Fix $\zeta\in\mathbb R^A_+$ and $a\in A$, and suppose that $C(\zeta)=\zeta$. If $\zeta$ is not $a$-satiated, then $C(\zeta\vee q\chi_a)_a>\zeta_a$.
--
--   Differences from the source:
--   - encoding: choice function $C:\mathbb R^E_+\to\mathbb R^E_+$ and its conditions → a function on $\mathbb R^E$ whose conditions all quantify over nonnegative inputs only; continuity is `ContinuousOn C ℝ^E_+`; reason: values off $\mathbb R^E_+$ are never used; sequential continuity on a metric space is `ContinuousOn`
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Lemma 3.3, p. 9

import Mathlib
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale

namespace StableFairRandom

/-- **Lemma 3.3** (Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided
Discrete-Concave Market, arXiv:2606.18574v2, Lemma 3.3, p. 9). Let `C : ℝ^A_+ → ℝ^A_+` be a
consistent and persistent choice function with `C(x) ≤ q1` for every `x ∈ ℝ^A_+`. Fix
`ζ ∈ ℝ^A_+` and `a ∈ A` with `C(ζ) = ζ`. If `ζ` is not `a`-satiated, then
`C(ζ ∨ qχ_a)_a > ζ_a`.

**Formalization Note.** `A` is any finite type; `q` is the paper's fixed positive integer
(Section 2.1); `qχ_a` is `Pi.single a q`; `a`-satiation is `IsSatiated C ζ a`
(`C(y)_a ≤ ζ_a` for all `y ≥ ζ`, p. 9). -/
theorem lemma_3_3 {A : Type*} [Fintype A] [DecidableEq A] (q : ℕ) (hq : 0 < q)
    (C : (A → ℝ) → A → ℝ) (hC : IsChoiceFunction C) (hcons : IsConsistentCF C)
    (hpers : IsPersistentCF C) (hbd : IsBoundedCF q C)
    (ζ : A → ℝ) (hζ : 0 ≤ ζ) (a : A) (hfix : C ζ = ζ) (hns : ¬ IsSatiated C ζ a) :
    ζ a < C (ζ ⊔ Pi.single a (q : ℝ)) a := by sorry

end StableFairRandom
