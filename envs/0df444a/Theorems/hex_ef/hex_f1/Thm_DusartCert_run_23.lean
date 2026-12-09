-- Prove2me | Theorems.hex_ef.hex_f1.Thm_DusartCert_run_23
-- name    : DusartCert.run_23
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-10-16T20:37:43.412972+00:00
-- url     : https://prove2.me/theorems/eff1ccd8-a23e-46ed-b215-f33a59752719
-- title:
--   Dusart finite-range certificate, block 23
-- statement:
--   The kernel checker `DusartCert.run` with $Q=2^{64}$ accepts certificate block 23 (definition `DusartCert.Gen.items23`) and maps the state
--
--   $$(3499757, 24, 33165865565823600403, 295192168403659644, 3499757)\ \longmapsto\ (3594643, 17, 33198239062610841350, 295192172967369872, 3594643),$$
--
--   where a state is (current wheel candidate $n$, wheel index, $Q$-scaled upper sum of $1/p$ over primes $11\le p<n$, $Q$-scaled upper sum of $-\log(1-1/p)-1/p$ over the same primes, left end of the next mesh cell). Every mesh cell closed inside the block passed its check.
--
--   This is one of 24 blocks of the kernel-checked finite range of Dusart's Theorem 6.10; the blocks chain, from the initial state $(11,1,0,0,10372)$ to $n=3594643$.
-- source:
--   P. Dusart, Estimates of some functions over primes without R.H., arXiv:1002.0442 (2010), Theorem 6.10 (upper bound for x ≥ 10372) and Theorem 5.2 (k = 2, η = 0.2, x ≥ 3 594 641); the proof of Theorem 6.10 closes the range below 3 594 641 by a computer check.

import Definitions.hex_bf.hex_8a.Def_DusartCertData_23

theorem DusartCert.run_23 :
    DusartCert.run (2 ^ 64) 4823768287920834435 DusartCert.Gen.items23 (3499757, 24, 33165865565823600403, 295192168403659644, 3499757) =
    some (3594643, 17, 33198239062610841350, 295192172967369872, 3594643) := by sorry
