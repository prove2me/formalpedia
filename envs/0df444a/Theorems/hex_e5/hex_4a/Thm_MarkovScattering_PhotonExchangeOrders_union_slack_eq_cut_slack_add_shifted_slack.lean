-- Prove2me | Theorems.hex_e5.hex_4a.Thm_MarkovScattering_PhotonExchangeOrders_union_slack_eq_cut_slack_add_shifted_slack
-- name    : MarkovScattering.PhotonExchangeOrders.union_slack_eq_cut_slack_add_shifted_slack
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:24:50.44516+00:00
-- url     : https://prove2.me/theorems/e54af5e6-6519-54d6-bd64-d3f634ea265b
-- title:
--   Matter-line cut invariants under a momentum shift
-- statement:
--   Let $S,T$ be disjoint photon label sets with momentum sums $q_S,q_T$. For incoming momentum $p$, squared momentum function $Q$, and squared mass $m^2$, define $X(U)=Q(p-q_U)-m^2$. Then $X(S\cup T)=X(S)+Q(p-q_S-q_T)-Q(p-q_S)$. When $X(S)=0$, the combined denominator reduces to the shifted denominator for emitting $T$ from the on-shell intermediate momentum $p-q_S$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/814c735e5e3e5c4ca4d0d8c07230971078a4c100/MarkovScattering/PhotonExchangeOrders.lean#L89-L101

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators Nat

variable {K G : Type*}
variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V]

theorem MarkovScattering.PhotonExchangeOrders.union_slack_eq_cut_slack_add_shifted_slack [AddCommGroup K]
    (momentumSq : V → K) (q : ι → V) (p : V) (massSq : K)
    (S T : Finset ι) (hST : Disjoint S T) :
    momentumSq (p - ∑ i ∈ S ∪ T, q i) - massSq =
      (momentumSq (p - ∑ i ∈ S, q i) - massSq) +
        (momentumSq ((p - ∑ i ∈ S, q i) - ∑ i ∈ T, q i) -
          momentumSq (p - ∑ i ∈ S, q i)) := by sorry
