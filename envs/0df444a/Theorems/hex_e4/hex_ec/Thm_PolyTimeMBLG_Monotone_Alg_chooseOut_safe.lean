-- Prove2me | Theorems.hex_e4.hex_ec.Thm_PolyTimeMBLG_Monotone_Alg_chooseOut_safe
-- name    : PolyTimeMBLG.Monotone.Alg.chooseOut_safe
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:38:34.643222+00:00
-- url     : https://prove2.me/theorems/e4ecbb4a-32ac-5e0d-946b-23fca282337c
-- title:
--   Non-crucial moments: the output is unmarked and above a marked word
-- statement:
--   Let $S$ be a list of marked words in $\{0,1\}^n$. If some upper cover of a marked word is unmarked (the moment is not crucial), then the generator's output is a word $y\notin S$ with $x\preceq y$ for some $x\in S$.
--
--   Consequently, for every monotone $f$ with $S\subseteq f^{-1}(1)$, the output lies in $f^{-1}(1)\setminus S$: non-crucial moments never produce a mistake.
-- source:
--   Jimenez, Kozachinskiy, Opazo, Polynomial-Time Mistake-Bounded Language Generation, STOC 2027 submission #402, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/402.pdf, Section 5, proof of Theorem 11, pp. 7-8

import Mathlib
import Definitions.hex_56.hex_f6.Def_PolyTimeMBLG_Monotone_MinCountGenerator

namespace PolyTimeMBLG.Monotone.Alg

theorem chooseOut_safe {n : ℕ} (S : List (Fin n → Bool)) (hist : List (List Bool))
    (h : (safeCands (S.map List.ofFn)).isEmpty = false) :
    ∃ y : Fin n → Bool, chooseOut n (S.map List.ofFn) hist = List.ofFn y ∧ y ∉ S ∧
      ∃ x ∈ S, x ≤ y := by sorry

end PolyTimeMBLG.Monotone.Alg
