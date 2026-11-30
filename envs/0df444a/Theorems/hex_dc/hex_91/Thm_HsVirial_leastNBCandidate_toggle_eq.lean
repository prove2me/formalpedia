-- Prove2me | Theorems.hex_dc.hex_91.Thm_HsVirial_leastNBCandidate_toggle_eq
-- name    : HsVirial.leastNBCandidate_toggle_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:02.695905+00:00
-- url     : https://prove2.me/theorems/dc910ede-cc00-5570-be11-6958e02a063c
-- title:
--   Hs Virial: least NBCandidate toggle eq
-- statement:
--   The Hs Virial construction uses the least NBCandidate toggle eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L144-L177
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L144-L177

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

theorem HsVirial.leastNBCandidate_toggle_eq {M : Matroid α} {A : Finset α}
    (h : IsNBCBad M A) :
    leastNBCandidate M (toggleEdge A (leastNBCandidate M A h))
        (by
          have hc := leastNBCandidate_isCandidate h
          exact ⟨leastNBCandidate M A h,
            mem_nbcCandidates.mpr
              ⟨nbcCandidate_mem_ground (candidate_toggleEdge hc),
                candidate_toggleEdge hc⟩⟩) =
      leastNBCandidate M A h := by sorry
