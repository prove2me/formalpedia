-- Prove2me | Theorems.hex_fa.hex_65.Thm_TCS500_Atlas_TCS7322
-- name    : TCS500.Atlas.TCS7322
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:57:05.386684+00:00
-- url     : https://prove2.me/theorems/fa65f509-5c08-530a-ab92-690af3ccfef4
-- title:
--   Factor-two approximation for shortest common superstring (TCS-7322)
-- statement:
--   Does there exist one uniform deterministic polynomial-bit-time algorithm that, given any explicit finite list of strings over an explicitly given finite alphabet, outputs a common superstring of length at most twice the minimum possible length? All occurrences are forward contiguous substrings. The input, zero-optimum convention and full bit-cost model are defined below. The algorithm need not use the maximum-overlap greedy rule.
--
--   For context, let $\mathcal R$ be the set of ratios achievable by the deterministic polynomial-bit-time algorithms defined below, and let $\rho_{\mathrm{SCS}}=\inf\mathcal R$.
--
--   An instance is an integer $\sigma\ge1$ and a finite list of finite strings $s_1,\ldots,s_k$ over $\Sigma=\{1,\ldots,\sigma\}$, where $k\ge0$. Encode $\sigma,k$, the length of each string and each symbol in binary with self-delimiting integer fields. For definiteness, encode $z\ge0$ by a unary prefix giving the bit length of $z+1$, a zero delimiter, then the binary expansion of $z+1$. The list contains every symbol explicitly; neither grammar compression nor an oracle representation is allowed. Let $L$ be the total number of input bits.
--
--   A feasible output is an explicit string $w\in\Sigma^*$ such that, for each $i$, there are strings $u_i,v_i$ with $w=u_i s_i v_i$. Occurrences are ordinary forward contiguous substrings; reversal, reverse complementation, subsequences and cyclic wraparound are not allowed. The objective $|w|$ counts symbols, not bits. Define $\operatorname{OPT}(I)$ as the minimum feasible length. Concatenating the input strings proves feasibility and finiteness. Empty and repeated input strings are allowed. If the list is empty or every member is empty, the optimum is zero, and every finite-factor algorithm must return the empty string. Strings contained in other input strings may be removed by preprocessing, but that work is charged.
--
--   An admissible algorithm is one finite deterministic multitape Turing-machine program. For its chosen ratio $r$, some constants $K>0$ and integer $d\ge1$ bound its total steps by $K(L+1)^d$ on every encoded input. It rejects malformed encodings within that bound. On valid inputs it always outputs a feasible string satisfying the claimed ratio. Reading, preprocessing, integer and symbol operations and writing the complete output all count as bit steps. The program has no advice, randomness or free oracle. Its program and polynomial may depend on $r$, but not on input size or on the instance.
--
--   The infimum is over ratios achievable with one such global guarantee. It need not itself be achievable by a single algorithm. Known constant-factor algorithms make the set nonempty, so $\rho_{\mathrm{SCS}}$ is finite and at least one. A lower bound on this infimum concerns all deterministic polynomial-time algorithms; a bad input for one particular heuristic is insufficient. No separation assumption such as $\mathrm{P}\ne\mathrm{NP}$ is built into this existence question. In particular, an algorithmic or hardness claim conditional on an assumption yields only a conditional bound unless that assumption is also proved.
--
--   Prove in Lean that a uniform deterministic polynomial-bit-time algorithm always outputs a superstring at most twice optimal in length, or rule out every such algorithm on the specified list encoding.
-- source:
--   TCS-7322, Factor-two approximation for shortest common superstring, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7322. Nikolai Chukhin; Alexander S. Kulikov; Ivan Mihajlin; Alexander Smal A Tight Cycle-Cover Inequality for Shortest Common Superstring, §§1 and 2.5, Theorem 3.1: cycle-cover inequality and its 7/3 general-approximation consequence; Theorem 3.3 limits that inequality, not all algorithms. https://eccc.weizmann.ac.il/report/2026/157/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Strings.lean (TCS500.Full.D.superstring).

import Definitions.hex_68.hex_d0.Def_TCS500_D_Structures

theorem TCS500.Atlas.TCS7322 :
    TCS500.Full.D.superstring := by sorry
