-- Prove2me | Theorems.hex_ef.hex_ef.Thm_QRandSelfRed_lemma_4_8
-- name    : QRandSelfRed.lemma_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:04.650641+00:00
-- url     : https://prove2.me/theorems/efef41eb-e9a7-5d99-9a25-0f9e974fd87e
-- title:
--   Lemma 4.8 — under conditions (1), (2) Extract stops within ⌈log₂ b⌉ + 1 levels and appends a certified pair outside W_G
-- statement:
--   Let $V$ be any subspace and $G$ certified. Consider a run of Extract$(v,G)$ driven by the child lists $\mathrm{lst}(u)$ and the equality-test answers $\mathrm{test}(u)$ of the child vectors $u$ it generates. Suppose (1) every generated child $u\in W_G$ has $Mu\in\mathrm{lst}(u)$; (2) every generated child whose selected value $\mathrm{Select}(u,\mathrm{lst}(u))$ is not $Mu$ gets the answer No; and the tests are one-sided (a No answer means the selected value is wrong). If $v\notin W_G$ and $\mathrm{wt}(v)\le b$, then the run has at most $\lceil\log_2b\rceil+1$ recursive levels, appends a pair $(g,Mg)$, $G$ extended by it is certified, and $\dim W_G$ increases by at least one.
--
--   Differences from the source:
--   - generalization: the hidden BR subspace V → every subspace V; reason: the proof uses no property of V
--   - reading: an invocation of Extract with fresh tables and restricted verification → a run (extractRun) determined by the child lists lst(u) and the test answers test(u) of the generated child vectors, conditions (1) and (2) on those children; reason: each child vector occurs once along a run, so this describes every execution
--   - reading: restricted verification has no false positives (used in the proof, Lemma 3.8) → hypothesis: a No answer on a generated child implies its selected value is wrong; reason: the abstract test answers must carry the verifier's one-sidedness, which every run of the paper's verifier has
--   - reading: at most O(log b) recursive levels → at most ⌈log₂ b⌉ + 1 levels, the paper's H (Section 4.4, p. 29); reason: the explicit bound of the paper; O(log b) read literally would give 0 levels at b = 1
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 4.8, p. 27

import Definitions.hex_79.hex_74.Def_QRandSelfRed_Extract

namespace QRandSelfRed

open Matrix

/-- **Lemma 4.8 (Extraction progress)** (arXiv:2609.39823v1, Lemma 4.8, p. 27). "Assume that
the initial list `G` is certified. Suppose that throughout one invocation of `Extract(v, G)` the
following two conditions hold for the current list `G`: 1. Every generated child list `ℒ_i` for
a child vector `v_i ∈ W_G` contains `Mv_i`; 2. Every extraction equality test whose selected
value is not the correct product returns No. If `v ∉ W_G` and `wt(v) ≤ b`, then `Extract(v, G)`
returns after at most `O(log b)` recursive levels, appends one certified pair `(g, Mg)`, and
increases `dim(V + span{g′ : (g′, h′) ∈ G})` by at least one."

For every subspace `V` and every run of `Extract` driven by child lists `lst` and test answers
`test` (`extractRun`, fuel `n`): conditions 1 and 2 on the child vectors generated in the run,
and the one-sidedness of the equality tests (restricted verification has no false positives: a
No answer means the selected value is wrong), imply that the run has at most `⌈log₂ b⌉ + 1`
levels (the paper's `H`, Section 4.4) and appends a pair `(g, Mg)` whose addition increases
`dim W_G` by at least one. -/
theorem lemma_4_8 {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝔽)
    (V : Submodule 𝔽 (Fin n → 𝔽)) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (hG : Certified M G)
    (lst : (Fin n → 𝔽) → List (Fin n → 𝔽)) (test : (Fin n → 𝔽) → Bool) (v : Fin n → 𝔽)
    (b : ℕ)
    (h1 : ∀ u ∈ (extractRun M lst test n v).2.2, u ∈ WG V G → M *ᵥ u ∈ lst u)
    (h2 : ∀ u ∈ (extractRun M lst test n v).2.2, select M u (lst u) ≠ M *ᵥ u → test u = false)
    (hone : ∀ u ∈ (extractRun M lst test n v).2.2, test u = false → select M u (lst u) ≠ M *ᵥ u)
    (hv : v ∉ WG V G) (hwt : wt v ≤ b) :
    (extractRun M lst test n v).2.1 ≤ Nat.clog 2 b + 1 ∧
    (extractRun M lst test n v).1.2 = M *ᵥ (extractRun M lst test n v).1.1 ∧
    Certified M (G ++ [(extractRun M lst test n v).1]) ∧
    Module.finrank 𝔽 (WG V G) + 1 ≤
      Module.finrank 𝔽 (WG V (G ++ [(extractRun M lst test n v).1])) := by sorry
