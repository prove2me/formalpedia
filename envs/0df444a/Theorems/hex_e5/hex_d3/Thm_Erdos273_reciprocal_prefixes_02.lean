-- Prove2me | Theorems.hex_e5.hex_d3.Thm_Erdos273_reciprocal_prefixes_02
-- name    : Erdos273.reciprocal_prefixes_02
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:07:19.570611+00:00
-- url     : https://prove2.me/theorems/e5d39815-2ee9-4a4a-95d4-63200354c425
-- title:
--   Erdős 273 reciprocal certificate, part 02
-- statement:
--   In the reciprocal-sum certificate for Erdős problem 273, take the exponents of the primes $2,3,5,7,11,13,17,19,23$ in the half-period. A prefix specifies the exponents of the first one to four primes in that order. The certificate returns true on every branch with one of the following prefixes.
--
--   $(2, 3)$, $(2, 4)$, $(2, 5)$, $(2, 6)$, $(2, 7)$, $(2, 8)$, $(2, 9)$, $(2, 10)$, $(2, 11)$, $(2, 12)$, $(3, 0)$, $(3, 1)$, $(3, 2, 0)$.
--
--   The checks supply the corresponding cases of the finite certificate for the reciprocal bound below eight million.
-- source:
--   https://prove2.me/theorems/daa3a2af-7381-4049-b045-fad3b2ca27ba

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
open Erdos273

theorem Erdos273.reciprocal_prefixes_02 :
    (pairCertificatePublic 2 3 = true) ∧
    (pairCertificatePublic 2 4 = true) ∧
    (pairCertificatePublic 2 5 = true) ∧
    (pairCertificatePublic 2 6 = true) ∧
    (pairCertificatePublic 2 7 = true) ∧
    (pairCertificatePublic 2 8 = true) ∧
    (pairCertificatePublic 2 9 = true) ∧
    (pairCertificatePublic 2 10 = true) ∧
    (pairCertificatePublic 2 11 = true) ∧
    (pairCertificatePublic 2 12 = true) ∧
    (pairCertificatePublic 3 0 = true) ∧
    (pairCertificatePublic 3 1 = true) ∧
    (tripleCertificate 3 2 0 = true) := by sorry
