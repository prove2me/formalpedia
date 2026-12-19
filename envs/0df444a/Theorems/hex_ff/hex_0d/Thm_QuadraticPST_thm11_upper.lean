-- Prove2me | Theorems.hex_ff.hex_0d.Thm_QuadraticPST_thm11_upper
-- name    : QuadraticPST.thm11_upper
-- status  : Proved
-- author  : @frederico.cancado
-- created : 2026-12-19T01:35:28.985347+00:00
-- url     : https://prove2.me/theorems/ff0dd2b9-5d42-5150-a1a2-1825fd54948c
-- title:
--   Theorem 1.1 · A bipartite construction at every distance $d\ge 2$
-- statement:
--   There exists a natural constant $K$ such that for every integer $d\ge2$ one connected bipartite simple graph $H$ with adjacency matrix $A$ and vertices $x,y$ has
--   $$
--   \operatorname{diam}(H)=\operatorname{dist}_H(x,y)=d,\qquad
--   |V(H)|\le Kd^2,\qquad |E(H)|\le2048Kd^3.
--   $$
--   Every distance layer around $x$ has at most $Kd$ vertices. The same graph realizes the pseudo-equitable quotient $4096J_d$ with singleton endpoints $x,y$ and satisfies
--   $$
--   \exp(-i\pi A/8192)e_x=(-i)^d e_y.
--   $$
--   The time and the quotient scale are independent of $d$.
-- source:
--   Cançado, Coutinho and Jung Spier (2026), Hexagon 2612.02692v1, p. 1, Theorem 1.1, construction. https://github.com/frederico-cancado/quadraticPST/blob/8f0e64b582368ae7b08c6829145a46536c97c645/Paper.lean#L104-L121

import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
open Matrix Finset Asymptotics Filter Topology
open QuadraticPST

theorem QuadraticPST.thm11_upper :
    ∃ K : ℕ, ∀ d : ℕ, 2 ≤ d →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
        (_ : DecidableRel H.Adj) (x y : W),
        H.Connected ∧ H.IsBipartite ∧ H.diam = d ∧ H.dist x y = d ∧
        Fintype.card W ≤ K*d^2 ∧ H.edgeFinset.card ≤ K*2048*d^3 ∧
        (∀ i : ℕ, (univ.filter (fun z => H.dist x z = i)).card ≤ K*d) ∧
        Realizes H x y d 4096 false ∧
        (NormedSpace.exp (((-Complex.I) * ((Real.pi / 8192 : ℝ) : ℂ)) •
          H.adjMatrix ℂ)).mulVec (Pi.single x 1) =
          (-Complex.I)^d • (Pi.single y 1 : W → ℂ) := by sorry
