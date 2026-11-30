-- Prove2me | Theorems.hex_f3.hex_28.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_left_block07
-- name    : TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block07
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T12:56:34.121217+00:00
-- url     : https://prove2.me/theorems/f3282460-7a9f-4e6f-903a-ec747fe21cd6
-- title:
--   TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block07
-- statement:
--   Exact stable48-term integer Horner evaluation of8 vertical jet orders at theleft points112..127, after80-bit rounding. Uses proposed combined center values; mathematical interpretation requires separate center packet and analytic error proofs. No sign, winding, count or RH assertion.
-- source:
--   Platt DOI10.1090/mcom/3198. Attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_59.hex_e6.Def_TaoFivePrimes_RHBatch01VerticalCenterValuesLeft
import Definitions.hex_f7.hex_24.Def_TaoFivePrimes_RHBatch01VerticalJetsLeft

theorem TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block07 :
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  let p:=RHBatch01VerticalCenter.evaluate RHBatch01VerticalCenterValuesLeft.values (112+i) k
  (p.1/(2:Int)^48,p.2/(2:Int)^48))))=
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  RHBatch01ContourCoefficientData.decode (((((RHBatch01VerticalJetsLeft.rows)[(8*(112+i)+k)/512]?).getD [])[((8*(112+i)+k)%512)]?).getD 0)))) := by sorry
