-- Prove2me | Theorems.hex_89.hex_c9.Thm_HypersmoothCounterexamples_Comparisons_stabilize_displacements
-- name    : HypersmoothCounterexamples.Comparisons.stabilize_displacements
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:08.280166+00:00
-- url     : https://prove2.me/theorems/89c933a1-3ea1-4cda-9ee7-793bd5287383
-- title:
--   Lemma 5.2 — Uniform crop witnesses for independent slides
-- statement:
--   The tester $A_k$ is the equal-grade common-future relation on $k$ families of growing increasing words. The parameters $b_N$ and $Q_N$ control padding and finite-coordinate continuity. Let $L_N$ be the length of the common sign word $\theta_{0,N}$ and set $J_N=2NL_N$.
--
--   Let $f$ be a Borel homomorphism from $A_k$ to $S_D(A)$, with $A$
--   standard Borel. Prescribe finite alphabet sizes $2b_n+1$ for shell
--   $n$, large enough for the closed walks above, and finite radii $Q_n$.
--   There are successive alphabets $I_{j,n}\subseteq\mathbb N$ of those sizes,
--   ordered first by shell and then by component, and a common head of
--   $N\ge1$ shells with the following properties.
--
--   1. On the compact product $\mathcal K=\prod_{n,j}[I_{j,n}]^{s_n}$ every bit of every output symbol, in a fixed Borel injection $A\hookrightarrow 2^\mathbb N$, is continuous. If $A$ is finite, agreement through shells $n<l$ already determines $f$ on $[0,Q_l]^D$.
--
--   2. Delete $L_N$ ranks at each end of each tail alphabet ($n\ge N$). For every simultaneous positive slide of the tail words of component $j$ inside these remaining alphabets, keeping the head and all other components fixed, there is one pair $a_j,b_j'\in[0,J_N]^D$ of crop witnesses, independent of both endpoints. Thus the fixed movement $t_j=b_j'-a_j$ works in the forward direction, and $-t_j$ in reverse, from any site all of whose coordinates are at least $J_N$.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Lemma 5.2 (cmp:stabilize), TeX line 362

import Definitions.hex_50.hex_05.Def_QuadrantSlides20261127
set_option autoImplicit false
universe u
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.stabilize_displacements (k D : ℕ) (hk : 1 ≤ k)
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (f : TesterSpace k → Quadrant D → A) (hf : Measurable f)
    (hHom : ∀ x y, TesterRel k x y → ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hCode : Measurable code) (hInjective : Function.Injective code)
    (b Q : ℕ → ℕ) (hRanks : enoughRanksForClosedWalks b) :
    ∃ (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D),
      SlideStabilization f code b Q I head N a a' := by sorry
