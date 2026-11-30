-- Prove2me | Theorems.hex_e4.hex_e7.Thm_ContiguousCake597_Approximate_MEM_room_answer
-- name    : ContiguousCake597.Approximate.MEM.room_answer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:19.87299+00:00
-- url     : https://prove2.me/theorems/e4e78f40-fb9b-4571-84c7-aeb0598bff6b
-- title:
--   A complete room yields an $arepsilon$-envy-free allocation
-- statement:
--   Let $D$ be valid cake data with $n=d+1$ agents, let $M\ge1$ and $\varepsilon>0$, and suppose
--   $$4\cdot\max_{i,k}\lambda_{i,k}\le\varepsilon M,$$
--   where $\lambda_{i,k}$ ranges over all density levels. Let $R$ be a complete room for the owner labeling. Let $T$ be the allocation whose cuts are those of vertex $0$ of $R$ divided by $M$, and in which agent $i$ receives the label of the vertex of $R$ it owns. Then $T$ is a complete contiguous allocation (the assignment is a bijection) and $T$ is $\varepsilon$-envy-free.
--
--   The reason is that all vertices of $R$ are within one grid step of each other, so each piece value moves by at most $\max\lambda/M$ between vertices. Each agent's assigned piece was a best piece at its own vertex.
-- source:
--   Kawase–Roy–Sanpui, STOC 2027 #597, §2 (PPAD membership of Contiguous-EF, cited); construction after Deng–Qi–Saberi 2012 §3 and Su 1999

import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs

namespace ContiguousCake597.Approximate.MEM

theorem room_answer {d : ℕ} (D : CakeData) (hD : D.Valid) (hd : D.n = d + 1) (M : ℕ) (hM : 1 ≤ M)
    (e : ℚ) (he : 0 < e) (hMe : 4 * maxLevel D ≤ e * M)
    (R : Room d) (hR : R.Complete M (cakeLab D M)) :
    ∃ T : Allocation ℚ D.n,
      (∀ j : Fin (D.n+1), T.cuts j = roomCuts M R ⟨j.val, by omega⟩) ∧
      (∀ i : Fin D.n, (T.assign i).val = roomAssign D M R i.val) ∧
      CakeAnswer D e T := by sorry

end ContiguousCake597.Approximate.MEM
