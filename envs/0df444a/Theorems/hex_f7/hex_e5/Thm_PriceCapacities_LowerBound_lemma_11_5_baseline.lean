-- Prove2me | Theorems.hex_f7.hex_e5.Thm_PriceCapacities_LowerBound_lemma_11_5_baseline
-- name    : PriceCapacities.LowerBound.lemma_11_5_baseline
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-28T12:18:26.945206+00:00
-- url     : https://prove2.me/theorems/f7e50f65-6869-466e-ad6b-3c8836edba4f
-- title:
--   Lemma 11.5, second bound — unrestricted-site coresets need order k over epsilon squared
-- statement:
--   For every real $z\ge1$, integer $k\ge2$, and $0<\varepsilon<1$, there is an unweighted finite set in a Euclidean space such that every nonnegative weighted coreset preserving the unconstrained clustering cost at power $z$ for all queries of at most $k$ centers has $$|\operatorname{supp} Q|\ge\frac{k}{1024\varepsilon^2}.$$ Coreset representatives may be placed anywhere in the ambient space. This is the quadratic-in-precision inequality in equation (46).
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Section 11. https://github.com/sudarshanshy/capacitated-coresets-lean/blob/54b6ee5f3275d21e77246f3ab4ab7e2d0d207ae5/source/Capacitated_Coresets_28.pdf

import Definitions.hex_c8.hex_93.Def_PriceCapacities_LowerBound_UnconstrainedModel
open CapacitatedCoresets

namespace PriceCapacities.LowerBound

theorem lemma_11_5_baseline {z : ℝ} (hz : 1 ≤ z) (k : ℕ) (hk : 2 ≤ k) {ε : ℝ}
    (hε : 0<ε) (hε₁ : ε<1) :
    DistinctUnconstrainedHardInstance k z ε ((1/1024:ℝ)*baselineRate k ε) := by sorry

end PriceCapacities.LowerBound
