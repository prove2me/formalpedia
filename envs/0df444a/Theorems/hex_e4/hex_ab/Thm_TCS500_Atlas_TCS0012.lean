-- Prove2me | Theorems.hex_e4.hex_ab.Thm_TCS500_Atlas_TCS0012
-- name    : TCS500.Atlas.TCS0012
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:51:51.519529+00:00
-- url     : https://prove2.me/theorems/e4ab195b-e398-5721-b035-8a9b94569e5a
-- title:
--   Average-case NP hardness from \(\mathrm{P} \ne  \mathrm{NP}\) (TCS-0012)
-- statement:
--   Is the following implication true in the ordinary uniform Turing-machine model?
--
--
--   $$
--   \mathrm{P}\ne\mathrm{NP}\quad\Longrightarrow\quad
--   \exists L\in\mathrm{NP}\ \exists S\in\mathrm{PSamp}\ :\ (L,D^S)\notin\mathrm{AvgP}.
--
--   $$
--
--
--   Here $S$ is one exact polynomial-time sampler, $D^S=(D^S_n)_{n\ge1}$ its output distribution ensemble, and $\mathrm{AvgP}$ means deterministic, always-correct computation with the positive-moment runtime bound below. Thus the conclusion requires one fixed language and one fixed feasible sampling procedure for which no exact deterministic decider has average polynomial running time. No additional hardness or derandomization hypothesis may be assumed.
--
--   All algorithms have one fixed finite program, use ordinary multitape Turing machines with finite tape alphabets and unit-cost transitions, and receive explicit binary strings. There is no oracle or nonuniform advice. Randomized machines obtain independent fair coin bits; reading input, generating coins, computing intermediate data and writing output all take time.
--
--   A language is a set $L\subseteq\{0,1\}^{*}$. It belongs to $\mathrm{P}$ if one deterministic machine decides membership on every input $x$ within $a(|x|+1)^d$ steps for fixed positive integers $a,d$. It belongs to $\mathrm{NP}$ if there are a deterministic polynomial-time verifier $V$ and fixed positive integers $a,d$ such that $x\in L$ exactly when some binary certificate $y$ of length at most $a(|x|+1)^d$ satisfies $V(x,y)=1$. The verifier is total and polynomial time in its full input length. The premise concerns these total decision classes.
--
--   A sampler $S\in\mathrm{PSamp}$ is one randomized machine which, on unary input $1^n$, $n\ge1$, halts on every random tape within $q(n)=a(n+1)^d$ steps, for fixed positive integers $a,d$ depending on $S$. It outputs a finite binary string of length at most $q(n)$, possibly the empty string. Put $D^S_n(x)=\Pr[S(1^n)=x]$. Sampling is exact, not an approximation, and its time bound holds for every coin sequence. The parameter $n$ need not equal the sampled string length. These probabilities form a finite distribution: one may regard the random tape as $q(n)$ fair bits, with unused bits ignored.
--
--   An exact decider $A$ for $L$ is one deterministic machine that, on the explicitly separated pair $(1^n,x)$, halts and returns $1$ exactly when $x\in L$, for every $n\ge1$ and every binary string $x$, including strings of zero probability under $D^S_n$. It cannot answer 'unknown'. Let $T_A(1^n,x)$ be its number of transitions, charged at least one step. There is no worst-case polynomial-time requirement on this decider. By definition,
--
--
--   $$
--   (L,D^S)\in\mathrm{AvgP}\quad\Longleftrightarrow\quad
--   \exists A\ \exists\eta>0\ \exists C>0\ \exists k\in\mathbb N_{\ge1}\ \forall n\ge1:
--   \sum_x D^S_n(x)T_A(1^n,x)^{\eta}\le C(n+1)^k,
--
--   $$
--
--
--   where $A$ must be an exact decider and $\eta,C$ are real constants. The sum is over the finite support of $D^S_n$. The algorithm and constants may depend on $L,S$ but not on $n$. Nonmembership means that for every such $A,\eta,C,k$, some $n\ge1$ violates the inequality. It is not necessary to violate it at every sufficiently large length.
--
--   This is the positive-moment convention for average polynomial time. It allows $\eta\ne1$; the definition is not a bound on expected runtime itself and does not permit incorrect membership answers. The existentially selected sampler is part of the distributional problem, not input to the decider, which may have its fixed description built into its program.
--
--   Give a complete mathematically correct proof checked in Lean of the displayed implication or its logical negation, under the stated uniform models and quantifiers. An affirmative result must, from $\mathrm{P}\ne\mathrm{NP}$ alone, establish a fixed $L\in\mathrm{NP}$ and a fixed exact strict-polynomial-time sampler for which every deterministic exact decider fails every positive-moment polynomial bound. The sampler and language cannot depend on the decider being challenged. A negative result must prove $\mathrm{P}\ne\mathrm{NP}$ together with $(L,D^S)\in\mathrm{AvgP}$ for every permitted $L,S$; an oracle separation or a barrier for one reduction method is not that negation. A complete proof of the implication may use the premise without separately proving it. Partial improvements, an additional unproved hardness assumption, or a failure of one particular algorithm do not establish the target.
-- source:
--   TCS-0012, Average-case NP hardness from \(\mathrm{P} \ne  \mathrm{NP}\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0012. Avi Wigderson Mathematics and Computation, Draft dated 6 August 2019; Section 4.4, printed pp. 43–44, especially Open Problem 4.6 read. Earlier 2018 edition remains in provenance; this is the actual inspected edition https://www.math.ias.edu/files/Book-online-Aug0619.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Average.lean (Atlas500.GroupC.TCS0012).

import Definitions.hex_fe.hex_80.Def_TCS500_C_Proofs

theorem TCS500.Atlas.TCS0012 :
    Atlas500.GroupC.TCS0012 := by sorry
