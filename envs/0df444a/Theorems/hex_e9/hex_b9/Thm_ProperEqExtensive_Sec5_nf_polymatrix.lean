-- Prove2me | Theorems.hex_e9.hex_b9.Thm_ProperEqExtensive_Sec5_nf_polymatrix
-- name    : ProperEqExtensive.Sec5.nf_polymatrix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:41:53.644778+00:00
-- url     : https://prove2.me/theorems/e9b9afc2-a9d4-514b-92f8-fece8d8c83b5
-- title:
--   Normal-form polymatrix games are polymatrix EFGs
-- statement:
--   Normal-form polymatrix games are polymatrix extensive-form games.
--
--   Let $G$ be an $n$-player normal-form polymatrix game. Player $i$ has the pure strategies $\{0,\dots,a_i\}$, and for every ordered pair $i\ne j$ there is a rational payoff matrix $A_{ij}$, so that
--
--   $$
--   u_i(s)=\sum_{j\ne i}A_{ij}\big(s_i,s_j\big).
--   $$
--
--   View $G$ as an extensive-form game in sequence form, with one decision point per player at the root. Then this extensive-form game is polymatrix in the sense of the source: for every player $i$ there are matrices $B_{ij}$ such that on the product of the sequence-form polytopes
--
--   $$
--   u_i(x)=\sum_{j\ne i}x_i^{\top}B_{ij}\,x_j .
--   $$
--
--   The source makes this remark after Lemma 5.4: "Two-player games are obviously polymatrix, as are normal-form polymatrix games." Polymatrix structure is what makes the circuit of Lemma 5.4 piecewise linear and puts proper equilibria of these games in PPAD, by Theorem 5.7(2).
--
--   **Formalization Note** The embedded game is `nfEFG n a u` (platform definition `ProperEqExtensive_NFEmbed`) with $u_i(s)=\sum_{j\in[n]\setminus\{i\}}A_{ij}(s_i,s_j)$. The polymatrix property is `EFG.IsPolymatrix`. In the proof, $B_{ij}$ is $A_{ij}$ padded with a zero row and a zero column for the root sequence $\varnothing$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5, p. 14 (PDF p. 16), paragraph after Lemma 5.4: 'Two-player games are obviously polymatrix, as are normal-form polymatrix games.'

import Mathlib
import Definitions.hex_85.hex_d9.Def_ProperEqExtensive_NFEmbed

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem nf_polymatrix (n : ℕ) (a : Fin n → ℕ) (A : ∀ i j : Fin n, Fin (a i + 1) → Fin (a j + 1) → ℚ) :
    (nfEFG n a (fun i s => ∑ j ∈ Finset.univ.erase i, A i j (s i) (s j))).IsPolymatrix := by
  sorry

end ProperEqExtensive.Sec5
