-- Prove2me | Theorems.hex_e8.hex_25.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_left_block03
-- name    : TaoFivePrimes.rh_high_height_vertical_center_eval_left_block03
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T09:06:48.824397+00:00
-- url     : https://prove2.me/theorems/e8253aed-fec1-4e76-bf80-10a260551b95
-- title:
--   TaoFivePrimes.rh_high_height_vertical_center_eval_left_block03
-- statement:
--   Exact stable48-term integer Horner evaluation of8 vertical jet orders at theleft points48..63, after80-bit rounding. Uses proposed combined center values; mathematical interpretation requires separate center packet and analytic error proofs. No sign, winding, count or RH assertion.
-- source:
--   Platt DOI10.1090/mcom/3198. Attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_bd.hex_fc.Def_TaoFivePrimes_RHHighVerticalCenterValuesLeft
import Definitions.hex_41.hex_0e.Def_TaoFivePrimes_RHHighVerticalJetsLeft

theorem TaoFivePrimes.rh_high_height_vertical_center_eval_left_block03 :
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  let p:=RHHighVerticalCenter.evaluate RHHighVerticalCenterValuesLeft.values (48+i) k
  (p.1/(2:Int)^48,p.2/(2:Int)^48))))=
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  RHHighContourCoefficientData.decode (((((RHHighVerticalJetsLeft.rows)[(8*(48+i)+k)/512]?).getD [])[((8*(48+i)+k)%512)]?).getD 0)))) := by sorry
