-- Prove2me | Theorems.hex_de.hex_dd.Thm_LocalDecodersFT_lemma_4_4
-- name    : LocalDecodersFT.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:46.618574+00:00
-- url     : https://prove2.me/theorems/dedd7872-504e-58d5-81df-91a2ac0db559
-- title:
--   Lemma 4.4 — message persistence (repetition code)
-- statement:
--   Let $X$ be a defect worldline of a run of the repetition-code decoder from the default configuration, alive at the times $0,\dots,T$. For every $t\in\{1,\dots,T\}$ and every $t'\in[t,T]$,
--   $$m(X(t),t')=1.$$
--
--   Every site visited by a defect keeps its message for as long as the defect lives.
--
--   Differences from the source:
--   - generalization: a defect worldline alive exactly at t = 0, …, T in a run whose initial errors lie in an interval of width W → every worldline alive at least at t = 0, …, T, in a run from the default configuration with any initial errors; reason: the paper's worldlines satisfy the hypothesis; nothing in the statement uses the width W or the termination at T
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 4.4, p. 30

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

namespace LocalDecodersFT

/-- Lemma 4.4 (message persistence; arXiv:2609.11457v2, p. 30). For every defect worldline `X`
of a run of the repetition-code decoder from the default configuration, alive at the times
`0, …, T`, every `t ∈ {1, …, T}` and every `t' ∈ [t, T]`, `m(X(t), t') = 1`. -/
theorem lemma_4_4 (q : ℕ) (hq : 2 ≤ q) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ)
    (hX : IsRepWorldline (repRun q E) X T) (t t' : ℕ) (ht1 : 1 ≤ t) (htt' : t ≤ t')
    (ht'T : t' ≤ T) :
    (repRun q E t').m (X t) = true := by sorry

end LocalDecodersFT
