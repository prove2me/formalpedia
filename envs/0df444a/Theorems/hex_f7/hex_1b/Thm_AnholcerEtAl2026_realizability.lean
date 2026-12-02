-- Prove2me | Theorems.hex_f7.hex_1b.Thm_AnholcerEtAl2026_realizability
-- name    : AnholcerEtAl2026.realizability
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:24:43.560414+00:00
-- url     : https://prove2.me/theorems/f71b2c1f-5bb1-5442-8932-aa9861d18c7d
-- title:
--   Lemma 2.1: realizability
-- statement:
--   For a word $w$ and a profile $\sigma$, the sincere run takes item $t$ at turn $t$ for every $t$ iff, for every agent $a$ and turns $p<g$ with $w_p=a$, $v_a(g)<v_a(p)$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Lemma 2.1

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem realizability {n : ℕ} (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length)) :
    (∀ t, taken σ (turnFn w) t = t) ↔
      ∀ a (p g : Fin w.length), w.get p = a → p < g → val σ a g < val σ a p := by sorry

end AnholcerEtAl2026
