-- Prove2me | Theorems.hex_e1.hex_44.Thm_EnumeratingComplexity224_Dichotomy_process_elementary
-- name    : EnumeratingComplexity224.Dichotomy.process_elementary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:05.52427+00:00
-- url     : https://prove2.me/theorems/e144210d-9a14-51e7-b4cb-44c191185c39
-- title:
--   Elementary properties of the slow process (Lemma 14 core)
-- statement:
--   For the process $N$ of §3.1 built from machines $M^*$, $P^*$ and parameters $k,l$:
--
--   1. $N^t(w)\subseteq P^{*\,t}(w)$ for all $t$ and $w$.
--   2. $t\mapsto N^t(w)$ is non-decreasing.
--   3. Fix a stage $t\ge1$, an intermediate table of the collecting loop at stage $t$, and a finite set $F$. The probability that the slow ant $w$ satisfies condition (3) for $F$ is the number of rank-$t$ cylinders counted, divided by $2^t$:
--   $$\Pr_w\bigl[w \text{ free},\ B(w)\subseteq F\subseteq P^{*\,t}(w)\bigr]=\frac{\mathrm{batchCount}}{2^t}.$$
--   4. At the end of every stage $t\ge1$ no finite set $F$ satisfies the collecting condition (3) any more, because the loop runs for $2^{k+2}$ iterations, which is enough to exhaust it.
--
--   These facts are the measure and monotonicity bookkeeping behind Lemmas 16–18.
-- source:
--   Shekhovtsov, Vereshchagin, Zakharov, Enumerating Complexity Revisited, STOC 2027 submission #224, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/224.pdf, Lemma 14(a),(b), p.8 and the iteration bound on the collecting loop, p.7

import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

namespace EnumeratingComplexity224.Dichotomy

theorem process_elementary (m p : Machine) :
    (∀ (k l t : ℕ) (w : Tape),
      position (slowState m p k l t w) ⊆ stageOutput p [] [] w t) ∧
    (∀ (k l : ℕ) (w : Tape), Monotone (fun t => position (slowState m p k l t w))) ∧
    (∀ (k l t j : ℕ) (F : Finset ℕ), 1 ≤ t →
      let b := collectLoop p k t j (scatterTable m p l t (history m p k l (t - 1)))
      tapeMeasure {w | eligible p t F (tapePrefix w t, lookup (tapePrefix w t) b) = true} =
        ENNReal.ofReal ((batchCount p t F b : ℝ) / (2 : ℝ) ^ t)) ∧
    (∀ (k l t : ℕ) (F : Finset ℕ), 1 ≤ t →
      collectable p k t F (history m p k l t) = false) := by sorry

end EnumeratingComplexity224.Dichotomy
