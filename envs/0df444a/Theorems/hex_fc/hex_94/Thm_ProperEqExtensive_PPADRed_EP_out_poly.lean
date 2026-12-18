-- Prove2me | Theorems.hex_fc.hex_94.Thm_ProperEqExtensive_PPADRed_EP_out_poly
-- name    : ProperEqExtensive.PPADRed.EP.out_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:30:54.824183+00:00
-- url     : https://prove2.me/theorems/fc94f87a-641f-534d-875e-ad36b11bd786
-- title:
--   Rounding and printing the extracted profile in polynomial time
-- statement:
--   Polynomial-time output of the rounded extracted profile.
--
--   There is a function $O$, computable in polynomial time on a multitape Turing machine, that maps a game code $\langle\Gamma\rangle$ and a list $\ell$ of rationals to the code of the profile $x$ given by
--
--   $$x_i[\sigma] = \operatorname{ratRound}\big(\ell_{\mathrm{off}_i+\sigma},\, 2^{(|\langle\Gamma\rangle|+10)^3}\big),$$
--
--   with missing entries read as $0$. Here $\operatorname{ratRound}(r,H)$ is the continued-fraction convergent of $r$ with denominator at most $H$ that is closest to $r$, and $\mathrm{off}_i$ is the offset of player $i$'s block of sequences.
--
--   This is the last algorithmic step of the extraction in the PPAD membership proof. The coordinates of an LP vertex are rounded to the nearby rational limit point, and the resulting profile is printed.
--
--   **Formalization Note** The output is `EFG.encProfile (Ext.extOut Γ l)`; the input is encoded with Complexitylib's `encPair encBits (encList Encoding.encRat)`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7 (2), p. 15-16 (PPAD membership: the exact equilibrium is read off a vertex of the frozen LP, Lemma 5.3/5.5).

import Mathlib
import Definitions.hex_59.hex_3d.Def_ProperEqExtensive_PPADRed_Ext
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair

namespace ProperEqExtensive.PPADRed.EP

open ProperEqExtensive

theorem out_poly : ∃ O : List Bool × List ℚ → List Bool, Turing.MultiTapeTM.ComputableInPolyTime O (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits (Turing.MultiTapeTM.encList Encoding.encRat)) Turing.MultiTapeTM.encBits ∧ ∀ (Γ : EFG) (l : List ℚ), O (Γ.enc, l) = Γ.encProfile (Ext.extOut Γ l) := by sorry

end ProperEqExtensive.PPADRed.EP
