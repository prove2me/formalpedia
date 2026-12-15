-- Prove2me | Theorems.hex_ea.hex_1a.Thm_LangtonsAnt_run_stretchN_low
-- name    : LangtonsAnt.run_stretchN_low
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.376112+00:00
-- url     : https://prove2.me/theorems/ea1a5916-7233-590d-9e35-7359f76b6e20
-- title:
--   Low-side run commutation with $n$-period stretching
-- statement:
--   Let $L : \mathrm{Leveling}$, $s \in \mathbb{Z}$, and $k \in \mathbb{N}$. For every $n \in \mathbb{N}$ and state $\sigma : \mathrm{State}$, if $\forall i < k,\; L.\mathrm{lev}((\mathrm{run}(i, \sigma)).\mathrm{pos}) < s - 4$ and $L.\mathrm{lev}((\mathrm{run}(k, \sigma)).\mathrm{pos}) < s$, then $k$ steps commute with $n$-fold seam stretching $\mathrm{stretchN}(L, s, n, \sigma)$:
--
--   $$\mathrm{run}(k, \mathrm{stretchN}(L, s, n, \sigma)) = \mathrm{stretchN}(L, s, n, \mathrm{run}(k, \sigma)).$$
--
--   This is the low-side half of Lemma 3.2, allowing arbitrarily many periods to be inserted ahead of a low-side trajectory segment.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 239–262).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L239-L262

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.run_stretchN_low (L : Leveling) (s : Int) (k : Nat) :
    ∀ (n : Nat) (σ : State), (∀ i, i < k → L.lev (run i σ).pos < s - 4) → L.lev (run k σ).pos < s →
      run k (stretchN L s n σ) = stretchN L s n (run k σ) := by sorry
