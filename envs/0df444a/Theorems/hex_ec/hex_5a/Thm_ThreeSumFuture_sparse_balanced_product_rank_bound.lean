-- Prove2me | Theorems.hex_ec.hex_5a.Thm_ThreeSumFuture_sparse_balanced_product_rank_bound
-- name    : ThreeSumFuture.sparse_balanced_product_rank_bound
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:23:47.388045+00:00
-- url     : https://prove2.me/theorems/ec5ab7f5-6024-519c-a4b8-c4587530df6b
-- title:
--   An adaptive interpolation bound for balanced ternary 3SUM products
-- statement:
--   Let P and Q be finite sets of predecessor and query vectors, with all coordinates of queries at most two. Each query is incident to at least d predecessors and each predecessor to at most D queries, and all incident predecessors are coordinatewise below the query. Assume |P| binom(D,t) binom(|Q|-t,m-t) < binom(|Q|,m). Some m-query batch then has the following property. Any linear point-evaluation stencils that exactly extract the queried coefficient on all pairs of balanced homogeneous ternary monomials must use at least md divided by ((2L+1)t) distinct evaluation nodes when t>0, where L is the number of coordinates. The evaluation points, supports and coefficients may be chosen after observing the batch.
-- source:
--   Original composition of the finite batch obstruction and the balanced-product stencil rank lemma. Algorithmic context: Chan, Itakura, Ma and Yu, https://arxiv.org/abs/2610.42012.

import Theorems.hex_fc.hex_31.Thm_ThreeSumFuture_adaptive_cache_batch_obstruction
import Theorems.hex_40.hex_eb.Thm_ThreeSumFuture_balanced_product_stencil_layer_rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

set_option maxHeartbeats 1500000

theorem ThreeSumFuture.sparse_balanced_product_rank_bound {I E K : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Field K]
    (queries predecessors : Finset (I → ℕ))
    (hqueries : ∀ q ∈ queries, ∀ i, q i ≤ 2)
    (neighbors : predecessors → Finset queries)
    (hbelow : ∀ p : predecessors, ∀ q ∈ neighbors p, ∀ i, p.val i ≤ q.val i)
    (m t d D : ℕ)
    (hdegUpper : ∀ p : predecessors, (neighbors p).card ≤ D)
    (hdegLower : ∀ q : queries, d ≤ (Finset.univ.filter fun p : predecessors => q ∈ neighbors p).card)
    (hChoose : predecessors.card * (D.choose t * (queries.card - t).choose (m - t)) <
      queries.card.choose m) :
    ∃ batch : Finset queries, batch.card = m ∧
      ∀ (point : E → I → K) (stencil : (I → ℕ) → Finset E) (coeff : (I → ℕ) → E → K),
        (∀ q ∈ batch, ∀ a b : I → ℕ, (∀ i, a i ≤ 2) → (∀ i, b i ≤ 2) →
          (∑ i, a i) = (∑ i, q.val i) / 2 → (∑ i, b i) = ((∑ i, q.val i) + 1) / 2 →
          (∑ e ∈ stencil q.val, coeff q.val e * ∏ i, point e i ^ (a i + b i)) =
            if (fun i => a i + b i) = q.val then 1 else 0) →
        m * d ≤ (2 * Fintype.card I + 1) * (batch.biUnion fun q => stencil q.val).card * t := by sorry
