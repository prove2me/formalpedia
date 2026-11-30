-- Prove2me | Theorems.hex_f0.hex_cd.Thm_FullHolant_Supplement_lemma_F_6_5_partition_from_support
-- name    : FullHolant.Supplement.lemma_F_6_5_partition_from_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:16.045044+00:00
-- url     : https://prove2.me/theorems/f0cdfe42-7200-48b2-8caa-0fea4520dc7a
-- title:
--   Section F.6.5.1 — minimal nonzero vectors of $L_\pi$ are the blocks, so the support determines $\pi$
-- statement:
--   This is the statement "for nonzero $g$, its support determines $\pi$" from the definition of the class $P_N$ in Section F.6.5.1.
--
--   Let $\pi$ be a partition of a finite set $V$ into nonempty blocks, and let
--   $$L_\pi=\operatorname{span}_{\mathbb F_2}\{\mathbf 1_C:\ C\in\pi\}$$
--   be the space of unions of blocks; since the blocks are disjoint, sums of block indicators correspond to unions of blocks. Then:
--
--   1. **Minimal vectors are blocks.** A set $X\subseteq V$ is an inclusion-minimal nonempty element of $L_\pi$ exactly when $X$ is one of the blocks of $\pi$;
--   2. **The span determines the partition.** If two partitions $\pi,\pi'$ of $V$ satisfy $L_\pi=L_{\pi'}$, then $\pi=\pi'$.
--
--   For a nonzero tensor $g\in P_N(V)$ with $\operatorname{supp}(g)=a+L_\pi$, the space $L_\pi$ is the set of differences of support points. By item 2, the support of $g$ alone recovers the block partition $\pi$, which is why the paper can speak of "the" partition of $g$.
--
--   **Formalization Note.** Elements of $L_\pi$ are represented as finite sets, namely the unions $\bigcup S$ of subfamilies $S\subseteq\pi$, written `π.parts.powerset.image (fun S => S.sup id)`. Partitions are Mathlib `Finpartition V`, whose blocks are nonempty.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Section F.6.5.1 ('For nonzero g, its support determines pi: the inclusion-minimal nonzero vectors of L_pi are precisely the block indicators.'), p.F-40 (PDF p.58).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_6_5_partition_from_support {α : Type} [DecidableEq α] {V : Finset α} (π : Finpartition V) :
    (∀ X : Finset α,
      (X ∈ π.parts.powerset.image (fun S => S.sup id) ∧ X.Nonempty ∧
        ∀ Y ∈ π.parts.powerset.image (fun S => S.sup id), Y.Nonempty → Y ⊆ X → Y = X) ↔
      X ∈ π.parts) ∧
    (∀ π' : Finpartition V,
      π.parts.powerset.image (fun S => S.sup id) = π'.parts.powerset.image (fun S => S.sup id) →
      π = π') := by sorry

end FullHolant.Supplement
