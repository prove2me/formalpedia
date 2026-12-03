-- Prove2me | Theorems.hex_f7.hex_ca.Thm_CityPRG_bm_prg
-- name    : CityPRG.bm_prg
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T23:28:58.624884+00:00
-- url     : https://prove2.me/theorems/f7ca6562-2090-5b43-8d4f-ca743848bca5
-- title:
--   Blum–Micali generator is pseudorandom
-- statement:
--   For every permutation $f$ of a nonempty finite type, predicate $h$, length $m$ and distinguisher $D$: $\mathrm{Adv}^{\mathrm{prg}}_{\mathrm{bmGen}}(D)\le\sum_{i<m}\mathrm{Adv}^{\mathrm{hc}}_{f,h}(\mathrm{bmRed}(i,\mathrm{yaoPred}(D,i)))$.
-- source:
--   Blum, Micali, How to Generate Cryptographically Strong Sequences of Pseudo-Random Bits, SIAM J. Comput. 1984, https://doi.org/10.1137/0213053; Yao, Theory and Applications of Trapdoor Functions, FOCS 1982, https://doi.org/10.1109/SFCS.1982.45

import Mathlib
import Definitions.hex_13.hex_66.Def_CityPRG

namespace CityPRG

/-- **Blum–Micali generator is pseudorandom** (Blum–Micali 1984, via Yao 1982). Let `f` be a
permutation of a finite type `X` and `h : X → Bool`. For every output length `m` and
distinguisher `D`, the PRG advantage of `D` against `bmGen f h m` is at most the sum over
positions `i` of the hardcore advantages of the fixed reductions
`bmRed f h i (yaoPred D i)`. -/
theorem bm_prg {X : Type} [Fintype X] [Nonempty X] (f : X → X) (hf : Function.Bijective f)
    (h : X → Bool)
    {m : ℕ} (D : Dist m) :
    advPRG (bmGen f h m) D ≤ ∑ i : Fin m, advHC f h (bmRed f h i (yaoPred D i)) := by sorry

end CityPRG
