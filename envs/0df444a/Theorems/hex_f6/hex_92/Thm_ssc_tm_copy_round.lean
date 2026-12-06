-- Prove2me | Theorems.hex_f6.hex_92.Thm_ssc_tm_copy_round
-- name    : ssc_tm_copy_round
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:49.475605+00:00
-- url     : https://prove2.me/theorems/f6922b18-0076-5a61-aeb0-7ba404bb3e7b
-- title:
--   Copying one symbol across a delimited work area
-- statement:
--   One round moves a nonblank symbol across the remaining source and existing output, restores the source and advances the source cursor. Its exact transition count is twice the length of the intervening corridor plus six.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, TM implementation of encoded query copying

import Definitions.hex_95.hex_4a.Def_SscCopy

theorem ssc_tm_copy_round (x : Ssc.Symbol) (afterSource beforeCopy left right : List Ssc.Symbol) (pos lo hi : ℤ)
    (hx : x≠.blank) (src : Ssc.Symbol.blank∉afterSource) (dst : Ssc.Symbol.blank∉beforeCopy)
    (low : lo≤pos) (high : pos+1+afterSource.length+1+beforeCopy.length≤hi) :
    let corridor := afterSource++.blank::beforeCopy
    Ssc.Segment Ssc.copyMachine lo hi (Ssc.copyCfg 0 .blank left (x::corridor++ .blank::right) pos)
      (2*corridor.length+6) (Ssc.copyCfg 0 .blank (x::left) (corridor++x::right) (pos+1)) := by sorry
