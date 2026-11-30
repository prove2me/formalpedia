-- Prove2me | Theorems.hex_eb.hex_c6.Thm_WatsonPseudodeterminism_MASeparation_LB_card_slice_struct_pos
-- name    : WatsonPseudodeterminism.MASeparation.LB.card_slice_struct_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:38.717739+00:00
-- url     : https://prove2.me/theorems/ebc66723-077b-59c7-9301-96a8f0bee075
-- title:
--   Consistent structured slices are nonempty
-- statement:
--   If $h\ge1$ and $z\in\{0,1\}^m$ agrees with the assignment $c$ of a structure $s=(a,b,c)$, then the slice $S^{a,b}_z$ is nonempty: on fixed blocks $g(a_i,b_i)=c_i=z_i$, and on free blocks both values of the gadget are attained.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §2.2 (p. 7)

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- A structured slice consistent with z is nonempty when h ≥ 1. -/
theorem card_slice_struct_pos (h m : ℕ) (hh : 1 ≤ h) (s : GadgetStructure h m)
    (z : Fin m → Bool) (hz : s.Agrees z) : 0 < (slice s.rectangle z).card := by sorry

end WatsonPseudodeterminism.MASeparation.LB
