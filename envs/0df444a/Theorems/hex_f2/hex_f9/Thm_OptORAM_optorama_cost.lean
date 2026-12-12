-- Prove2me | Theorems.hex_f2.hex_f9.Thm_OptORAM_optorama_cost
-- name    : OptORAM.optorama_cost
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-12T18:23:41.086772+00:00
-- url     : https://prove2.me/theorems/f2f98faa-44df-54d2-9e84-cdd4e21b4fdc
-- title:
--   OptORAMa machine meets the headline cost and space bound
-- statement:
--   Assume two hypothesis bundles: `hX : Headline.CombXAStmt` (a Prop whose body is, verbatim up to the `HTSecureXA` copy `Headline.Lazy.HTSecureXA`, the statement of the accepted `OptHT.comb_ht_xa`) and `hC : Headline.RInst.AccC` (a structure of Props: the statements of the accepted `perfect_orp`, `intersperse_multi`, `tight_compaction`, `intersperse_rd`, and of `perfect_oram_960`). Take `w N lam` in the hard regime of `OptORAM.optorama_hard` (`1 ≤ N`, `32N ≤ 2^w`, `2^16 ≤ lam`, `log₂log₂ lam ≤ 2^16`, `(N+1)^4 < ℓ^ℓ`, `(10(x+1))^4 ≤ w`, `2^50 < ⌈log₂ N⌉+1`, where `ℓ = ⌊log₂ lam⌋`, `x = ⌊log₂ ℓ⌋`). Then for every fuel, the concrete OptORAMa machine `oramM (withR (hJ hX hC ⟨…⟩).toA (hJ hX hC ⟨…⟩).toR) : Machine w 1021` (the dispatcher built from the instance parameters `hJ`) satisfies `CostBound N M fuel (costBound N lam) (2^1200 (N + ℓ^12))`: every run of `T` accesses costs at most `2^1200 · T · (L + L²/ℓ² + x^9 + 1)` (`L = ⌈log₂ N⌉`) and only touches addresses `< 2^1200 (N + ℓ^12)`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine

-- Rationale: the cost conjunct of OptORAMa's hard regime; its proof (~0.2 MB) is cut out so that every proof file of optorama_hard stays under 1 MB.

set_option autoImplicit false

namespace OptORAM

open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.HBud
  Headline.HSched Headline.Access Headline.Rebuild
open Headline

variable {w : ℕ}

/-- **OptORAMa cost bound (piece of `OptORAM.optorama_hard`).** Given the hypothesis bundles `hX`
(the statement of `OptHT.comb_ht_xa`) and `hC` (the accepted circuit statements and `perfect_oram_960`),
in the hard regime (`hN … hL`, as in `optorama_hard`), the concrete 1021-register OptORAMa machine
`oramM (withR (hJ …).toA (hJ …).toR)` has, for every fuel, total cost at most
`2^1200 · T · (L + L²/ℓ² + x^9 + 1)` (`Headline.costBound N lam`) for `T` accesses and touches
addresses `< 2^1200 · (N + ℓ^12)`. -/
theorem optorama_cost (hX : CombXAStmt) (hC : AccC) (w N lam : ℕ) (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w)
    (hlam : 2 ^ 16 ≤ lam) (hx : Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16)
    (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
    (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) (hL : 2 ^ 50 < Nat.clog 2 N + 1) (fuel : ℕ) :
    CostBound N (oramM (withR (hJ hX hC ⟨hN, hNw, hlam, hx, hw, hL⟩).toA (hJ hX hC ⟨hN, hNw, hlam, hx, hw, hL⟩).toR))
      fuel (Headline.costBound N lam) (2 ^ 1200 * (N + Nat.log 2 lam ^ 12)) := by
  sorry

end OptORAM
