-- Prove2me | Theorems.hex_e1.hex_d7.Thm_TCS500_Atlas_TCS6783
-- name    : TCS500.Atlas.TCS6783
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:38.170495+00:00
-- url     : https://prove2.me/theorems/e1d7038b-4fcf-5308-aded-b8784c6150e7
-- title:
--   Four-additive spanners with four-thirds-power size (TCS-6783)
-- statement:
--   Does there exist a universal constant $C>0$ such that every connected simple undirected unweighted graph $G$ on $n\ge2$ vertices has a spanning subgraph $H$ with
--
--   $$
--   |E(H)|\le Cn^{4/3}\qquad\text{and}\qquad d_H(u,v)\le d_G(u,v)+4\quad\text{for all }u,v\in V(G)?
--   $$
--
--    Distances count edges. New edges, weights and vertices are not permitted, and no construction-time bound is imposed.
--
--   Each original edge has length one. $d_{G}(u,v)$ is the minimum number of edges in a path, with $d_{G}(u,u)=0$. A spanning subgraph H has the same vertex set and a subset of G’s edges, with unchanged unit lengths. If u,v are disconnected in H put $d_{H}(u,v)=\infty$, so the requirement forces H to be connected. The lower inequality $d_{H}(u,v)\ge d_{G}(u,v)$ follows from being a subgraph. The cost is number of retained edges; neither construction time nor weights, shortcuts, missing vertices, terminal subsets or faults are part of the model. New weighted edges would be an emulator and are not allowed. Restricting to connected inputs only removes disconnected bookkeeping; applying a universal bound componentwise recovers its usual all-graph form.
--
--   Prove in Lean that one constant $C$ suffices for every graph and all vertex pairs. A refutation must give, for every proposed $C$, a graph for which every spanning subgraph with at most $Cn^{4/3}$ edges violates the additive bound on some pair.
-- source:
--   TCS-6783, Four-additive spanners with four-thirds-power size, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6783. Reyan Ahmed; Greg Bodwin; Faryad Darabi Sahneh; Keaton Hamm; Mohammad Javad Latifi Jebelli; Stephen Kobourov; Richard Spence Graph spanners: a tutorial review, §8.4, item 1; PDF page 37 https://arxiv.org/abs/1909.03152. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Finite.lean (AtlasA.TCS6783).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS6783 :
    AtlasA.TCS6783 := by sorry
