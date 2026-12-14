-- Prove2me | Theorems.hex_f4.hex_f8.Thm_Prove2MeAbelianCoverPowerCycles_sharp_nineteen_sheets
-- name    : Prove2MeAbelianCoverPowerCycles.sharp_nineteen_sheets
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:33:34.558005+00:00
-- url     : https://prove2.me/theorems/f4f89355-d974-5cb3-a869-bf598aac45ba
-- title:
--   The sharp example on nineteen sheets
-- statement:
--   There is an antisymmetric voltage assignment in the cyclic group of order nineteen whose cover is connected and has no cycles of lengths 4, 8 or 16. [Original source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-abelian-covers/PROOF.md) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-abelian-covers/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ErdosGyarfasUniversalMain.lean)
-- source:
--   Erdős–Gyárfás power-of-two cycle question, abelian voltage-cover theorem in the Solved Conjectures proof, https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-abelian-covers/PROOF.md

import Definitions.hex_47.hex_a0.Def_Prove2MeAbelianCoverPowerCycles

open Prove2MeAbelianCoverPowerCycles

open scoped BigOperators

theorem Prove2MeAbelianCoverPowerCycles.sharp_nineteen_sheets :
    ∃ w : Fin 5 → Fin 5 → ZMod 19, ∃ hw : AntisymmetricVoltage w,
      (cover w hw).Connected ∧ ∀ x : Fin 5 × ZMod 19, ∀ p : (cover w hw).Walk x x,
        p.IsCycle → p.length≠4 ∧ p.length≠8 ∧ p.length≠16 := by sorry
