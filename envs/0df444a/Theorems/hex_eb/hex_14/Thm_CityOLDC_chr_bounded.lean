-- Prove2me | Theorems.hex_eb.hex_14.Thm_CityOLDC_chr_bounded
-- name    : CityOLDC.chr_bounded
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:56.139851+00:00
-- url     : https://prove2.me/theorems/eb148ce7-9b5c-5cec-b4a7-8479d96cf2ca
-- title:
--   CHR17 Thm. 1 for any smooth LDC
-- statement:
--   For every LDC $L$ with at least one index that is $2s$-smooth ($s\ge1$), every $B$ and every adaptive adversary $A$,
--   $$\mathrm{advCHR}_{L,B}(A)\le B\cdot2k^{2s-1}\big(B/|\mathrm{Pos}|\big)^{s-1}.$$
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; CHR17 Theorem 1

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **CHR17 Theorem 1** (generic LDC). For a `2s`-smooth LDC (`s ≥ 1`, at least one index) with `k` queries
into `M = |Pos|` positions, the adaptive view of `B` queries in the scheme with `k`
independent random permutations is within statistical distance
`B · 2 k^(2s-1) (B/M)^(s-1)` of `B` independent uniform position tuples. -/
theorem chr_bounded (L : LDC) [Nonempty L.Idx] (s : ℕ) (hs : 1 ≤ s) (hsm : L.Smooth (2 * s)) (B : ℕ)
    (A : OAdv L.Idx (Option (Fin L.k → L.Pos)) Bool) :
    advCHR L B A ≤
      B * (2 * (L.k : ℝ) ^ (2 * s - 1) * ((B : ℝ) / Fintype.card L.Pos) ^ (s - 1)) := by
  sorry

end CityOLDC
