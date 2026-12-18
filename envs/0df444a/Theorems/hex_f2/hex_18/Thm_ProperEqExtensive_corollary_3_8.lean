-- Prove2me | Theorems.hex_f2.hex_18.Thm_ProperEqExtensive_corollary_3_8
-- name    : ProperEqExtensive.corollary_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:59.563393+00:00
-- url     : https://prove2.me/theorems/f2184228-30c8-52d7-b9a9-b63a04c22710
-- title:
--   Corollary 3.8 — checking whether a profile is a proper equilibrium is NP-hard (two-player identical-interest polytope games)
-- statement:
--   The language of pairs (a valid instance of Theorem 3.3's class, a rational profile $(x,y)$) such that $(x,y)$ is a normal-form proper equilibrium is NP-hard under polynomial-time many-one reductions. In particular, checking whether a given profile is a proper equilibrium is NP-hard already for two-player identical-interest polytope games.
--
--   Differences from the source:
--   - generalization: two-player identical-interest polytope games → the subclass of Theorem 3.3 (player 1 explicit constraints, player 2 pure set {0,1}), with rational profiles; reason: hardness on this subclass implies hardness on the source class; it is the class used by the source argument
--   - encoding: "checking whether a given profile is a proper equilibrium" → the language of codes (instance, rational x, rational y), NP-hardness via CookPvsNP.PolyReducible; reason: profiles must be finite strings
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Corollary 3.8, p. 9 (PDF 11)

import Mathlib
import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Corollary 3.8, p. 9 (PDF 11): checking whether a given (rational) profile
is a normal-form proper equilibrium is NP-hard, already for two-player identical-interest polytope
games (player 1's polytope given by explicit linear constraints, player 2's pure set `{0, 1}`). -/
theorem corollary_3_8 : LangNPHard peCheckLang := by sorry

end ProperEqExtensive
