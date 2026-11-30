-- Prove2me | Theorems.hex_dc.hex_b2.Thm_ScalablePassiveQRAM_Device_final_history
-- name    : ScalablePassiveQRAM.Device.final_history
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:04.747864+00:00
-- url     : https://prove2.me/theorems/dcb2a21e-4471-5762-8472-b1143d0e1d29
-- title:
--   Final configuration of the ideal history
-- statement:
--   At the end of the schedule ($j=L$), the intended configuration $|\Phi_L(x,b,D)\rangle$ is the clean endpoint configuration at the output root carrier: every switch wire is vacant, the only active carrier is the root carrier of layer $L$ in state $|\star\rangle$, the address ports hold $x$, the memory holds $D$ and the bus port holds $b\oplus D_x$:
--
--   $$|\Phi_L(x,b,D)\rangle=|x\rangle_A|b\oplus D_x\rangle_B|D\rangle_M|\star\rangle_{C_{L,R}}|\emptyset\rangle_{\rm rest}.$$
--
--   This is the final step of the proof of Theorem 1 (p.20).
-- source:
--   Jain, Dalzell, Hann, Scalable Passive QRAM, STOC 2027 submission #129, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/129.pdf, proof of Theorem 1, p.20

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance final_historyDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance final_historyDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

/-- After the whole schedule the device is back in its clean endpoint configuration at the output
root carrier, with the bus flipped by the stored bit. -/
theorem final_history (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) :
    historyConfig n (length n) x b D = endpoint n (length n) x (xor b (D x)) D := by sorry

end ScalablePassiveQRAM.Device
