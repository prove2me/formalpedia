-- Prove2me | Theorems.hex_ec.hex_38.Thm_ssc_tm_filled_agreement
-- name    : ssc_tm_filled_agreement
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:12.92962+00:00
-- url     : https://prove2.me/theorems/ec38d074-ec38-50dd-a408-d7a8269d11f3
-- title:
--   The work and saved tracks both contain the full initial query
-- statement:
--   Two-sided tape evaluation on either completed track gives exactly the symbols of the original word at every integer address, including both infinite blank tails.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Computation model, work-tape initialization

import Definitions.hex_02.hex_76.Def_SscFillTrack

theorem ssc_tm_filled_agreement (word : List Ssc.Symbol) (q : ℕ) (lo hi : ℤ) :
    let original : Ssc.Cfg q × ℤ := (Turing.TM0.init word,0)
    let start : Ssc.Cfg (Ssc.trackStates q) × ℤ := (⟨Ssc.trackLive 0,Ssc.filledTape word⟩,1)
    Ssc.OnTrack 1 lo hi original start ∧ ∀ j : ℤ, Ssc.cell start (2*j)=Ssc.cell original j := by sorry
