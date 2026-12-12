-- Prove2me | Theorems.hex_eb.hex_80.Thm_OptORAM_optorama_hyb
-- name    : OptORAM.optorama_hyb
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-12T18:24:24.556961+00:00
-- url     : https://prove2.me/theorems/eb806d28-1d55-5ff9-96a5-ff523abf8f6f
-- title:
--   OptORAMa hybrid chain: first and last hybrid world are close
-- statement:
--   For every adversary `A`, horizon `T ≤ 2^w` and list `L` of simulated `P`-traces: the hybrid world `worldI A T X O L` (the OptORAMa execution in which the hash tables of the first `X` rebuild epochs are replaced by their CombHT simulators and the oblivious dictionary `P` by the trace list `L`), averaged over a uniform random oracle `O`, moves by at most `err w N lam T / 16` in total-variation distance (`Close`) between `X = 0` (every table real) and `X = T / 2^l0 lam` (every table simulated). `err w N lam T = T (N+1)² ℓ^(-ℓ/2)` for `T ≤ 2^w`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld

-- Rationale: hash-table hybrid chain of the OptORAMa security proof, cut out to keep proof files under 1 MB.

set_option autoImplicit false

namespace OptORAM

open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRelI Headline.Access
  Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

/-- **The hash-table hybrid chain (piece of `OptORAM.optorama_hard`).** For every adversary `A`,
horizon `T ≤ 2^w` and simulated `P`-trace list `L`, the hybrid world `worldI A T X O L` mixed over a
uniform oracle `O` changes by at most `err w N lam T / 16` in total variation between hybrid index
`X = 0` (all hash tables real) and `X = T / 2^l0` (all tables replaced by their simulators). -/
theorem optorama_hyb (A : Adversary w N) (T : ℕ) (hT : T ≤ 2 ^ w) (L : List Trace) :
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O => worldI hX hC h A T 0 O L)
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => worldI hX hC h A T (T / 2 ^ l0 lam) O L)
      (Headline.err w N lam T / 16) := by
  sorry

end OptORAM
