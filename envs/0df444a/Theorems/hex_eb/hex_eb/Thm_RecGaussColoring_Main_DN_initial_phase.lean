-- Prove2me | Theorems.hex_eb.hex_eb.Thm_RecGaussColoring_Main_DN_initial_phase
-- name    : RecGaussColoring.Main.DN.initial_phase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:47.485721+00:00
-- url     : https://prove2.me/theorems/ebebf796-2d88-5725-bd5c-24a994ad2e6a
-- title:
--   Blum's two-level structure: progress or a regular structure with $|T_1|\lesssim n^{1+1/(l+1)}/kk$
-- statement:
--   Throughout, $\mathrm{alg}_P$ and its subroutines are the algorithm of the definition file `Def_RecGaussColoring_Main_DN_Alg` (KTY24, Algorithms 1–4, with Blum's subroutines and integer thresholds); $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ is the progress target and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ Blum's parameter.
--
--   Fix $\zeta>0$ and integers $l,m$ with $m\ge 20(2l+1)$. There is $n_0$ such that for every parameter vector $P$ with Approx-IS depth $l$ and bin ratio $1+1/m$, and every 3-colourable graph $G$ on $n\ge n_0$ vertices satisfying the global conditions (fewer than $\Psi$ common neighbours, $\Psi\ge1$, $2n\le kk^2\Psi$) and minimum degree $\Delta\ge\sqrt n$, some candidate triple $(v,i,j)$ with sets $S=N(v)\cap I_j$, $T=N_i(S)$ satisfies one of:
--   1. Approx-IS on $G[T]$ returns an independent set $A$ with $n\le kk\,|A|$ (type-1 progress); or
--   2. $(S_1,T_1,\delta_1)=\mathrm{regularize}(S,T)$ is a regular two-level structure with root $v$ (that is, $S_1\subseteq N(v)$, $S_1,T_1\ne\emptyset$, degrees $S_1\to T_1$ at least $\Delta_1=\Delta n^{-\zeta}$, degrees $T_1\to S_1$ in $(\delta_1,6\delta_1]$) with
--   $$\delta_1\ \ge\ \frac{\Delta^2\,kk\,n^{-\zeta}}{n^{1+1/(l+1)}},\qquad |T_1|\ \le\ \frac{n^{1+1/(l+1)+\zeta}}{kk}.$$
--
--   This is the initial structure $H_1=(r_0,S_1,T_1)$ of KTY24 §2 in fixed-gap form: Blum's Corollary 9 gives a triple whose $T$ is at least $\tfrac12(1-5/m)$ red, Approx-IS then finds a large independent set unless $|T|$ is small, and regularization (KTY24 Lemma 10) produces the regular structure.
-- source:
--   A. Blum, New approximation algorithms for graph coloring, J. ACM 41(3) (1994), author version cs.cmu.edu/~avrim/Papers/coloring_worstcase.pdf, Theorems 7–8, Corollary 9, Lemma 11 and Proof of Theorem 5; Kawarabayashi–Thorup, Combinatorial coloring of 3-colorable graphs, FOCS 2012, arXiv:1205.1254, §2; Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), §2 and Lemma 10

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem initial_phase (ζ : ℝ) (hζ : 0 < ζ) (l m : ℕ) (hm : 20 * (2 * l + 1) ≤ m) :
    ∃ n₀ : ℕ, ∀ (P : Prm) (I : Graph3), P.lIS = l → P.binM = m → n₀ ≤ I.n → ThreeColorable I →
      GlobalOK P I → (I.n : ℝ) ^ (1 / 2 : ℝ) ≤ (minDeg I : ℝ) →
      ∃ x ∈ tripleList I P,
        (Independent I (approxIS I l (tripleSets I P x.1 x.2.1 x.2.2).2) ∧
          I.n ≤ P.kk I.n * (approxIS I l (tripleSets I P x.1 x.2.1 x.2.2).2).card) ∨
        (RoundCore I x.1
            (regularize I (tripleSets I P x.1 x.2.1 x.2.2).1 (tripleSets I P x.1 x.2.1 x.2.2).2).1
            (regularize I (tripleSets I P x.1 x.2.1 x.2.2).1 (tripleSets I P x.1 x.2.1 x.2.2).2).2.1
            (regularize I (tripleSets I P x.1 x.2.1 x.2.2).1 (tripleSets I P x.1 x.2.1 x.2.2).2).2.2
            ((minDeg I : ℝ) * (I.n : ℝ) ^ (-ζ)) ∧
          (minDeg I : ℝ) ^ 2 * (P.kk I.n : ℝ) * (I.n : ℝ) ^ (-ζ) / (I.n : ℝ) ^ (1 + 1 / ((l : ℝ) + 1)) ≤
            (((regularize I (tripleSets I P x.1 x.2.1 x.2.2).1
              (tripleSets I P x.1 x.2.1 x.2.2).2).2.2 : ℚ) : ℝ) ∧
          (((regularize I (tripleSets I P x.1 x.2.1 x.2.2).1
              (tripleSets I P x.1 x.2.1 x.2.2).2).2.1.card : ℕ) : ℝ) ≤
            (I.n : ℝ) ^ (1 + 1 / ((l : ℝ) + 1) + ζ) / (P.kk I.n : ℝ)) := by sorry

end RecGaussColoring.Main.DN
