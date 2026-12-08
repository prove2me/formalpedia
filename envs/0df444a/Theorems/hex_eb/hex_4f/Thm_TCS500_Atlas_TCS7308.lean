-- Prove2me | Theorems.hex_eb.hex_4f.Thm_TCS500_Atlas_TCS7308
-- name    : TCS500.Atlas.TCS7308
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:46.621398+00:00
-- url     : https://prove2.me/theorems/eb4f8033-b872-580f-8a87-aaf86236245d
-- title:
--   Bell nonlocality from finitely many copies of every entangled state (TCS-7308)
-- statement:
--   For every finite pair of local dimensions $d_A,d_B\ge2$ and every entangled state $\rho$ on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$, do there exist a finite integer $k\ge1$, local filters with strictly positive joint success probability, and finite families of local measurements for which the successfully filtered state obtained from $\rho^{\otimes k}$ has Bell-nonlocal correlations? Both filters act before the measurement settings are chosen. No auxiliary shared entangled state is supplied. The number of copies, filters, output dimensions and measurement families may depend on $\rho$.
--
--   A density matrix is a Hermitian matrix $X=X^\dagger$ with $v^\dagger Xv\ge0$ for all complex vectors $v$ and $\operatorname{Tr}X=1$. Dagger is conjugate transpose and trace is the sum of diagonal entries. A bipartite state is separable if it is a finite convex combination of product density matrices; entangled means not separable. No purity, rational-entry or efficient-preparation promise is imposed. The $k$ copies are independent copies of the same state. Regroup the tensor factors of $\rho^{\otimes k}$ into Alice's $(\mathbb C^{d_A})^{\otimes k}$ and Bob's $(\mathbb C^{d_B})^{\otimes k}$; each party may act jointly on all of its own copies.
--
--   A successful local filter is specified by finitely many rectangular complex matrices $A_j$ from Alice's input space to a finite output space $\mathbb C^{r_A}$, with $\sum_jA_j^\dagger A_j\le I$. It maps $X$ to $\mathcal F_A(X)=\sum_j A_jXA_j^\dagger$. Bob's filter $\mathcal F_B$ is defined by matrices $B_l$ and $\sum_lB_l^\dagger B_l\le I$, with output $\mathbb C^{r_B}$. Here $S\le I$ means $I-S$ is positive semidefinite. These are precisely finite-dimensional completely positive trace-nonincreasing maps. Their joint success probability and conditional output are
--
--   $$
--   q=\operatorname{Tr}\bigl[(\mathcal F_A\otimes\mathcal F_B)(\rho^{\otimes k})\bigr]>0,\qquad \sigma=\frac{(\mathcal F_A\otimes\mathcal F_B)(\rho^{\otimes k})}{q}.
--   $$
--
--    No lower bound on $q$ uniform over states or copy counts is required. The success flags may be compared before the measurement settings are chosen. The filters cannot depend on those settings. Local ancillary states are absorbed in the local maps; no entangled ancilla shared between the parties is permitted.
--
--   Let $X,Y,O_A,O_B$ be finite nonempty sets of settings and outcomes. For each $x\in X$, Alice's positive-operator-valued measurement is a family $(M_{\alpha|x})_{\alpha\in O_A}$ of positive semidefinite operators on $\mathbb C^{r_A}$ summing to identity. Define Bob's $(N_{\beta|y})_{\beta\in O_B}$ similarly. The conditional correlation is
--
--   $$
--   p(\alpha,\beta\mid x,y)=\operatorname{Tr}\bigl[\sigma(M_{\alpha|x}\otimes N_{\beta|y})\bigr].
--   $$
--
--    Measurement settings are independently selected after successful preparation; no communication is allowed after they are supplied. All outcomes are retained in this distribution, with no further postselection on outcomes or settings.
--
--   The correlation is Bell-local if there are a finite set $L$, nonnegative weights $w_\lambda$ summing to one, and normalized conditional probability distributions $u_\lambda(\alpha\mid x)$, $v_\lambda(\beta\mid y)$, such that
--
--   $$
--   p(\alpha,\beta\mid x,y)=\sum_{\lambda\in L}w_\lambda u_\lambda(\alpha\mid x)v_\lambda(\beta\mid y)
--   $$
--
--    for every setting and outcome. The weights cannot depend on $x,y$. For finite settings and outcomes this includes all local hidden-variable models, since deterministic response tables have a finite convex hull. Bell-nonlocal means no such representation exists. Equivalently, the distribution violates some linear Bell inequality valid for all local distributions. The target permits every finite Bell scenario, not only two settings or the CHSH inequality. Public shared randomness may select local procedures, but cannot turn a convex combination of Bell-local correlations into a nonlocal one; existence can therefore be tested for fixed filters and measurements as above. There is no computation, sample or circuit-size bound on the chosen operations.
--
--   Give a complete Lean-checked proof of the universal finite-copy assertion, or of its logical negation: there is one finite-dimensional entangled state for which every finite $k$, every allowed pair of filters with positive success probability, and every finite family of local measurements produces a Bell-local distribution. A positive proof need not bound $k$, filter success probability or violation size uniformly over states. A one-copy local model, including a model surviving every one-copy filter, does not establish the negative all-copy assertion. Activation with a different auxiliary entangled state, a network with additional parties, or a test with quantum inputs does not establish the specified bipartite target. Bell violation and filter positivity are exact mathematical conditions; approximate numerical evidence alone is insufficient.
-- source:
--   TCS-7308, Bell nonlocality from finitely many copies of every entangled state, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7308. Yeong-Cherng Liang; Lluís Masanes; Denis Rosset All entangled states display some hidden nonlocality, arXiv:1210.0548; Physical Review A 86, 052115 (2012). Full introduction, stochastic-local-operation definitions and Theorem 3 checked. The repeated-copy filtered question is explicitly distinct from auxiliary-state activation. https://arxiv.org/abs/1210.0548. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Hamiltonians.lean (Atlas500.B.tcs7308).

import Definitions.hex_55.hex_1d.Def_TCS500_B_Crypto

theorem TCS500.Atlas.TCS7308 :
    Atlas500.B.tcs7308 := by sorry
