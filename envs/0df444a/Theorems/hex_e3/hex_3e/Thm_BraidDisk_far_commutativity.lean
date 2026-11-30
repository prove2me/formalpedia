-- Prove2me | Theorems.hex_e3.hex_3e.Thm_BraidDisk_far_commutativity
-- name    : BraidDisk.far_commutativity
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T02:03:19.870951+00:00
-- url     : https://prove2.me/theorems/e33e5e4c-0c04-5f68-bf4f-57b201cf334f
-- title:
--   Far commutativity $\sigma_i\sigma_j = \sigma_j\sigma_i$ for $|i-j| \ge 2$
-- statement:
--   The remaining defining relation of Artin's presentation, realized geometrically: elementary braids with non-adjacent indices commute,
--
--   $$[\sigma_i][\sigma_j] = [\sigma_j][\sigma_i],\qquad |i - j| \ge 2.$$
--
--   Formally the hypothesis is $2 \le |i - j|$ in $\mathbb{Z}$ on the indices $i, j \in \mathrm{Fin}(n-1)$, matching the relation set (1-1) of the referenced abstract definition `BraidsLinksMCG_ArtinBraidGroup`. This is the second family of relations the isomorphism of the goal theorem must respect (the source's Teorema 2.3.11, second displayed relation line).
-- source:
--   Gisele Lima de Amorim, O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes, TCC (Bacharelado em Matemática), Universidade Federal de Alagoas, 2023, https://perma.cc/GLU4-9VF2, section 2.3, Teorema 2.3.11, p. 52 (relation (1-1))

import Mathlib
import Definitions.hex_2e.hex_8c.Def_BraidDisk_eBraid

namespace BraidDisk
open scoped unitInterval

theorem far_commutativity (n : ℕ) (i j : Fin (n - 1)) (h : 2 ≤ |(i : ℤ) - (j : ℤ)|) :
    braidClass (eBraid n i) * braidClass (eBraid n j)
      = braidClass (eBraid n j) * braidClass (eBraid n i) := by
  sorry

end BraidDisk
