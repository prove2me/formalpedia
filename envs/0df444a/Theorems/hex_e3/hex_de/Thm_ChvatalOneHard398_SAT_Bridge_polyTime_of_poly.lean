-- Prove2me | Theorems.hex_e3.hex_de.Thm_ChvatalOneHard398_SAT_Bridge_polyTime_of_poly
-- name    : ChvatalOneHard398.SAT.Bridge.polyTime_of_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:06:47.76961+00:00
-- url     : https://prove2.me/theorems/e3dee95f-13c2-562c-a045-9609e8aa281f
-- title:
--   From the Boolean polynomial-time calculus to symbol-level polynomial time
-- statement:
--   Let $e_a:\alpha\to\mathrm{Sym}^*$ and $e_b:\beta\to\mathrm{Sym}^*$ be encodings of two types by words over the alphabet $\mathrm{Sym}=\{0,1,2,3\}$, and let $f:\alpha\to\beta$.
--
--   If the map $\mathrm{Coded}\,e_a\to\mathrm{Coded}\,e_b$, $a\mapsto f(a)$, is polynomial-time in the Boolean calculus `Poly` (where a value is represented by the two-bit-per-symbol code of its encoding word), then $f$ is computable in polynomial time by a multi-stack Turing machine reading $e_a(a)$ and writing $e_b(f(a))$ over the symbol alphabet:
--
--   $$\mathrm{Poly}\big(a\mapsto f(a)\big)\ \Longrightarrow\ \mathrm{PolyTime}\ e_a\ e_b\ f.$$
--
--   This lets every polynomial-time claim of the mission be proved compositionally in the `Poly` calculus.
--
--   **Formalization Note.** Both machines are Mathlib `TM2ComputableInPolyTime` structures; the statement only changes the alphabet by a letterwise recoding.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf (auxiliary: polynomial-time claims of Lemmas 18, 25 and Theorem 26)

import Mathlib
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge

namespace ChvatalOneHard398.SAT.Bridge
open OnlineCRS.Combine OAI.MetricKMedian.Binary.Automatic

theorem polyTime_of_poly {α β : Type} {ea : α → List Sym} {eb : β → List Sym} {f : α → β}
    (h : Poly (fun x : Coded ea => (⟨f x.val⟩ : Coded eb))) : PolyTime ea eb f := by sorry

end ChvatalOneHard398.SAT.Bridge
