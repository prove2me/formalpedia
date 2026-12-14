-- Prove2me | Theorems.hex_f4.hex_df.Thm_MindUpload_OmitMonotone_exactOneOmissionMonotoneCertificate
-- name    : MindUpload.OmitMonotone.exactOneOmissionMonotoneCertificate
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T04:32:11.417332+00:00
-- url     : https://prove2.me/theorems/f4df1d59-3009-54a7-a0dd-5e47718363ba
-- title:
--   Exact four-reading monotonicity audit with one suspect sample
-- statement:
--   An audit compares four ordered integer readouts $a,b,c,d$ with a prespecified nondecreasing calibration response. At most one reading may be discarded, and each retained reading may be corrected by at most $e$ integer units in either direction. For each pair of positions $i<j$, mark that pair when the earlier readout exceeds the later by more than $2e$.
--
--   Prove that a nondecreasing sequence of the three retained corrected readings exists if and only if there are neither two marked pairs with disjoint endpoints nor three positions with all three pairs marked. In particular, a large drop cannot always be explained by one bad measurement: two disjoint drops or a triangle of marked pairs rule that out. Ties after correction are allowed; exactly one position can be omitted without changing feasibility of the at-most-one omission question.
--
--   This is an audit for one simplified bounded-error calibration, inspired by the cited discussion of observation models. It neither assumes that a biological response must be monotone nor identifies a faulty sample when multiple omissions work.
-- source:
--   https://mind-upload.com/science.html

import Mathlib.Data.Int.Basic

namespace MindUpload.OmitMonotone

def Fits (e a b c : ℤ) : Prop :=
  ∃ x y z : ℤ, x ≤ y ∧ y ≤ z ∧
    a - e ≤ x ∧ x ≤ a + e ∧ b - e ≤ y ∧ y ≤ b + e ∧ c - e ≤ z ∧ z ≤ c + e

theorem exactOneOmissionMonotoneCertificate (e a b c d : ℤ) (he : 0 ≤ e) :
    (Fits e a b c ∨ Fits e a b d ∨ Fits e a c d ∨ Fits e b c d) ↔
    (let p := 2 * e < a - b
     let q := 2 * e < a - c
     let r := 2 * e < a - d
     let s := 2 * e < b - c
     let t := 2 * e < b - d
     let u := 2 * e < c - d
     ¬ (p ∧ u) ∧ ¬ (q ∧ t) ∧ ¬ (r ∧ s) ∧
       ¬ (p ∧ q ∧ s) ∧ ¬ (p ∧ r ∧ t) ∧ ¬ (q ∧ r ∧ u) ∧ ¬ (s ∧ t ∧ u)) := by sorry
end MindUpload.OmitMonotone
