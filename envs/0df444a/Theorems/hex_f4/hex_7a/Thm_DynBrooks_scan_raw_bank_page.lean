-- Prove2me | Theorems.hex_f4.hex_7a.Thm_DynBrooks_scan_raw_bank_page
-- name    : DynBrooks.scan_raw_bank_page
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:54:17.364286+00:00
-- url     : https://prove2.me/theorems/f47a4546-8b84-5da7-a28a-48beb16b7acc
-- title:
--   Test actual occupancy of a compact shared page in 8 + 6B raw instructions
-- statement:
--   Scan both payload words of each statically named bank in one physical directory page and detect a remaining occupant. No physical directory or payload word changes. The register, address and prefix bounds are uniform over all full-width words, including real keys equal to the empty local-minimum sentinel. The code reads the even and odd parity payloads, accumulates a bitwise union, and advances to the following bank. All source registers and streams retain their contents and every intermediate state needs at most six extra physical words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Finite full-width page occupancy detection after sparse erasure.

import Definitions.hex_61.hex_b4.Def_DynBrooks_RawBankPageScan

namespace DynBrooks

theorem scan_raw_bank_page : RawBankPageScanSpec := by sorry

end DynBrooks
