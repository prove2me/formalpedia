-- Prove2me | Theorems.hex_f3.hex_5e.Thm_MindUploadingTheory_binary_private_reconstruction_attained
-- name    : MindUploadingTheory.binary_private_reconstruction_attained
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:57:04.499265+00:00
-- url     : https://prove2.me/theorems/f35eb018-14fb-5550-b786-97b9d5c080cf
-- title:
--   The symmetric binary channel attains the reconstruction lower bound
-- statement:
--   The explicit symmetric channel with flip probability (1-delta)/(1+exp epsilon) is valid, private for every output event in both directions, and attains that worst-input error.
-- source:
--   Explicit attainment exercise for MUT-C22's binary achievable-region question; generalized randomized-response construction, Dwork–Roth §3.2 background.

import Definitions.hex_37.hex_e9.Def_MUT_BinaryPrivacy

namespace MindUploadingTheory

theorem binary_private_reconstruction_attained
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    validBinaryChannel (binaryOptimalChannel ε δ) ∧
    binaryDifferentialPrivacy ε δ (binaryOptimalChannel ε δ) ∧
    binaryWorstError (binaryOptimalChannel ε δ) =
      (1 - δ) / (1 + Real.exp ε) := by sorry

end MindUploadingTheory
