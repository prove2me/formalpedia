-- Prove2me | Theorems.hex_e5.hex_66.Thm_ssc_container_cover
-- name    : ssc_container_cover
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:18.855357+00:00
-- url     : https://prove2.me/theorems/e5664008-96cd-50f6-91bf-9428ecacc5f6
-- title:
--   Container lemma for finite downward-closed families (combinatorial conclusion)
-- statement:
--   If a downward-closed family on a finite labelled ground set has fewer than $d^\ell$ members of size at most $\ell$, with $\ell>0$ and real $d\ge1$, fewer than $d^\ell$ containers cover the family, each of size strictly less than $2\ell d$. This milestone concerns existence and sizes; the oracle enumeration costs are a separate obligation.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Lemma 3.1, combinatorial conclusion, p. 5

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Data.Real.Basic

theorem ssc_container_cover {n ell : ℕ} (family : Ssc.Family n) (d : ℝ)
    (hdown : Ssc.Downward family) (hell : 0 < ell) (hd : 1 ≤ d)
    (hfew : ((Ssc.small family ell).card : ℝ) < d ^ ell) :
    ∃ containers : Ssc.Family n, (containers.card : ℝ) < d ^ ell ∧
      (∀ C ∈ containers, (C.card : ℝ) < 2 * ell * d) ∧
      ∀ S ∈ family, ∃ C ∈ containers, S ⊆ C := by sorry
