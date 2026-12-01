-- Prove2me | Theorems.hex_df.hex_4c.Thm_PPADSIS_SubexpSIS_searchRTC_polyTime_sized
-- name    : PPADSIS.SubexpSIS.searchRTC_polyTime_sized
-- status  : Proved
-- author  : @arka
-- created : 2026-11-30T19:28:34.64205+00:00
-- url     : https://prove2.me/theorems/df4c8e3f-f9b9-57ff-a68e-a08e441a52bd
-- title:
--   Lemma 3.9 (efficiency half, padded input) — the exhaustive-search tree circuit is computable in polynomial time
-- statement:
--   Let $\Phi$ be the exhaustive-search tree circuit map `PPADSIS_SubexpSIS_SearchRTC`, which sends a Boolean circuit $\varphi$ with $n$ inputs to a regular tree circuit $\Phi(\varphi)$. The map
--   $$1^n\,0\,\langle\varphi\rangle\ \longmapsto\ \langle\Phi(\varphi)\rangle$$
--   is computable in polynomial time: one multi-stack Turing machine (Mathlib's `FinTM2` model, as in the published `PolyTimeComputable`) maps, for every circuit $\varphi$, the word consisting of $n$ ones, a zero, and the description $\langle\varphi\rangle$ to the description of $\Phi(\varphi)$, within a number of steps polynomial in the length of that word.
--
--   This is the efficiency half of Lemma 3.9 ("computed from $\varphi$ in polynomial time"), with the input padded as in the milestone statement `PPADSIS.SubexpSIS.lemma_3_9_sized`: the padding $1^n$ makes the input length at least the circuit size $|\varphi|$ of Definition 3.8, which counts input wires. The construction is syntactic: $\Phi(\varphi)$ copies the gates of $\varphi$, appends $n$ conjunctions, and repeats one fixed combining circuit with $2n+2$ gates $n$ times, so its description has length $O(n^2\log n+|\langle\varphi\rangle|)$. Together with `PPADSIS.SubexpSIS.searchRTC_spec` it gives `PPADSIS.SubexpSIS.lemma_3_9_sized` with $\Phi=$ `searchRTC`.
--
--   It replaces `PPADSIS.SubexpSIS.searchRTC_polyTime`, which measured time in $|\langle\varphi\rangle|$ alone and is false: $\langle\varphi\rangle$ writes $n$ in binary, so a circuit with many unused inputs has a description exponentially shorter than $\Phi(\varphi)$.
--
--   **Formalization Note** Polynomial time is `PPSLattice.PolyTimeOn (fun φ => unary φ.nIn ++ false :: φ.enc) (fun φ => (searchRTC φ).enc)`: it is required on every circuit, well formed or not, with descriptions `Circuit.enc` and `RTC.enc`.
-- source:
--   Arka Rai Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript), Lemma 3.9, p. 22 (with Definition 3.8, p. 22)

import Mathlib
import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
import Definitions.hex_9d.hex_64.Def_PPADSIS_SubexpSIS_SearchRTC

namespace PPADSIS.SubexpSIS

theorem searchRTC_polyTime_sized :
    PPSLattice.PolyTimeOn (fun φ : Circuit => unary φ.nIn ++ false :: φ.enc)
      (fun φ => (searchRTC φ).enc) := by sorry

end PPADSIS.SubexpSIS
