-- Prove2me | Theorems.hex_fe.hex_49.Thm_ConstGapCircuits_CG_subgroupProjector_commute
-- name    : ConstGapCircuits.CG.subgroupProjector_commute
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:02:00.654409+00:00
-- url     : https://prove2.me/theorems/fe49375c-bf2c-541d-9316-467cc3773940
-- title:
--   Projectors of elementwise commuting subgroups commute
-- statement:
--   Let $G$ be a compact Hausdorff group, $K,K'\le G$ closed subgroups such that $ab=ba$ for all $a\in K$, $b\in K'$, and $\rho$ a continuous unitary representation. Then
--
--   $$\Pi(\rho|K)\,\Pi(\rho|K')=\Pi(\rho|K')\,\Pi(\rho|K).$$
--
--   This is the fact $\Pi_i\Pi_j=\Pi_j\Pi_i$ for non-overlapping (or commuting) subgroups used in (2.11) and (3.6) of the source.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), eqs. (2.11), (3.6)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.subgroupProjector_commute {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K K' : ClosedSubgroup G) (hKK' : ∀ a ∈ K, ∀ b ∈ K', a * b = b * a) (ρ : UnitaryRep G) :
    subgroupProjector K ρ * subgroupProjector K' ρ = subgroupProjector K' ρ * subgroupProjector K ρ := by sorry

end ConstGapCircuits
