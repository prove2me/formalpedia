-- Prove2me | Theorems.hex_fe.hex_0d.Thm_P06_OddCycleTwoColorIPSCertificate
-- name    : P06_OddCycleTwoColorIPSCertificate
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T09:32:04.245797+00:00
-- url     : https://prove2.me/theorems/fe0d3e77-bf00-5e29-bccc-2b26e718e3e8
-- title:
--   An ordinary degree-four IPS certificate for an odd two-color cycle
-- statement:
--   Let n be odd and let e be any permutation of Fin n. In an ordinary multivariate polynomial ring over F₂, assign independent source variables to the two-color coverage constraint at each vertex and to the two same-color edge constraints from i to e(i). The explicitly defined certificate becomes zero when every source variable is set to zero, becomes the constant one when the source variables are replaced by their corresponding coverage and edge polynomials, and has total degree at most four counting vertex and source variables together. An odd directed cycle is a special case. The theorem does not assert the recursive Mycielski construction, a circuit-size bound, or optimality.
-- source:
--   P06 research archive, Mycielski coloring contradiction certificate: verified odd-cycle base only; no originality claim.

import Definitions.hex_22.hex_40.Def_P06_OddCycleCertificateModel

theorem P06_OddCycleTwoColorIPSCertificate (n : ℕ)
    (e : Equiv.Perm (Fin n)) (hn : Odd n) :
    (Mycielski.sourceCertificate e).eval₂
      (algebraMap (ZMod 2) (Mycielski.CyclePoly n))
      Mycielski.zeroSourceValuation = 0 ∧
    (Mycielski.sourceCertificate e).eval₂
      (algebraMap (ZMod 2) (Mycielski.CyclePoly n))
      (Mycielski.nativeSourceValuation e) = 1 ∧
    (Mycielski.sourceCertificate e).totalDegree ≤ 4 := by sorry
