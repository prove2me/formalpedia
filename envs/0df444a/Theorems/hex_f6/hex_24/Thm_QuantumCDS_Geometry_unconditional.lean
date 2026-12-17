-- Prove2me | Theorems.hex_f6.hex_24.Thm_QuantumCDS_Geometry_unconditional
-- name    : QuantumCDS.Geometry.unconditional
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:22:12.37073+00:00
-- url     : https://prove2.me/theorems/f6244e6b-cd87-5e2a-8db1-88f5f5f71f6d
-- title:
--   A robust price lower bound for the Walsh tensor at six sites
-- statement:
--   Let $m,q$ be nonnegative integers. Place four $m$-bit registers at the corners of a rectangle of width $w$ and height one centered at the origin. Read their labels as $x,y$ across the top and $x',y'$ across the bottom. Place two $q$-bit registers with labels $i,j$ at $(0,b/2)$ and $(0,-b/2)$. Assume
--
--   $$
--   0<w\le 1,\qquad b\ge 2,\qquad 10000b\le mw^2.
--   $$
--
--   Define the complex tensor
--
--   $$
--   T_{x,y,x',y',i,j}=(-1)^{x\cdot y}\mathbf{1}_{x=x'}\mathbf{1}_{y=y'}\mathbf{1}_{i=j},
--   $$
--
--   where the dot product is binary. Every tensor $Z$ of asymptotic price at most $2m+bq+mw^2/20$ on these sites satisfies
--
--   $$
--   \|T-Z\|_F^2>2^{-64}\|T\|_F^2.
--   $$
--
--   A price bound $p$ means that for every $\varepsilon>0$ and all sufficiently large $k$, the tensor power $Z^{\otimes k}$ is a sum of at most $2^{\varepsilon k}$ tensors. Each summand is obtained by local linear maps from equality wires of total cost at most $(p+\varepsilon)k$. A wire costs its Euclidean length times the binary logarithm of its alphabet size.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Quantum/GeometryFinal.lean#L9-L10

import Definitions.hex_d8.hex_1a.Def_SqrtCDS_Tile

open QuantumCDS
open QuantumCDS.Geometry

theorem QuantumCDS.Geometry.unconditional : TileObstruction := by sorry
