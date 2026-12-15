-- Prove2me | Theorems.hex_ea.hex_52.Thm_XYSort_sample
-- name    : XYSort.sample
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T19:39:40.156182+00:00
-- url     : https://prove2.me/theorems/ea52d306-a9d3-59a2-94cd-784eff1e6741
-- title:
--   Lemma 3.1 — Finite matching survival bound
-- statement:
--   For a family of size-$m$ matchings, the conditional probability that any retains fewer than $k$ edges is at most $|F|2^k(1-1/(2d^2))^m(|V|+1)$ for sampling rate $1/d$ conditioned on the modal size. This is the finite estimate before asymptotic specialization.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Definitions.hex_77.hex_ad.Def_XYSample

namespace XYSort
theorem sample {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (m k : ℕ) (F : Finset (Finset (V × V))) (hF : ∀ M ∈ F, IsMatching M ∧ M.card = m) :
    let s := (Fintype.card V + 1) / d
    let Ω := Finset.univ.filter (fun x : V → Fin d => sampleSize x = s)
    0 < Ω.card ∧
    (2*d^2)^m * (failures d s k F).card ≤
      F.card * 2^k * (2*d^2 - 1)^m * (Fintype.card V + 1) * Ω.card := by sorry
end XYSort
