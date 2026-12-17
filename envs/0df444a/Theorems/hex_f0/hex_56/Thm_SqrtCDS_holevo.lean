-- Prove2me | Theorems.hex_f0.hex_56.Thm_SqrtCDS_holevo
-- name    : SqrtCDS.holevo
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:20:28.412706+00:00
-- url     : https://prove2.me/theorems/f056ee76-7a3a-566b-ad91-c8261c08cdc4
-- title:
--   Information about a bit
-- statement:
--   Let $x,y$ be independent uniform $n$-bit strings and let $s$ be an independent fair bit. Alice and Bob share a state $\omega_{LR}$ independent of $x,y,s$. Alice applies a local channel depending on $x,s$ and Bob one depending on $y,s$. Denote their output registers by $U,V$. For each input pair let $I_{xy}$ be the Holevo information of $s$ in $UV$. Write $S$ for von Neumann entropy in bits. Fix $g>0$. There exist $c_g>0$ and $n_g$ depending only on $g$ such that, for every $n\ge n_g$,
--
--   $$
--   \left|\mathbb E_{x,y}(-1)^{x\cdot y} I_{xy}\right|\ge g
--   \quad\Longrightarrow\quad
--   \min\{S(\omega_L),S(\omega_R),\log_2(\dim U\dim V)\}\ge c_g\sqrt n.
--   $$
--
--   This gives separate lower bounds on shared entropy and communication from an information condition alone, without assuming decoding or privacy.
-- source:
--   Hexagon 2612.02818v1, §2.1, p. 2, Lemma 2, Eqs. (2)–(3). https://hexagonmath.org/2612.02818v1 · Lean source https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Proofs.lean#L122-L141

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model

theorem SqrtCDS.holevo : QuantumCDS.HolevoBound := by sorry
