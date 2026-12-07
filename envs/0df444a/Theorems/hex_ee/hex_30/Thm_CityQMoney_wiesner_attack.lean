-- Prove2me | Theorems.hex_ee.hex_30.Thm_CityQMoney_wiesner_attack
-- name    : CityQMoney.wiesner_attack
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:29:52.074966+00:00
-- url     : https://prove2.me/theorems/ee3005f2-1ba9-5d7f-86fd-5326e968e443
-- title:
--   An optimal single-qubit counterfeiting attack on Wiesner's money: success $3/4$
-- statement:
--   *(Molina–Vidick–Watrous 2012.)* For $n = 1$ there is a valid channel $\Phi$ from one qubit to two qubits with
--
--   $$
--   \operatorname{wiesnerAdv}(\Phi) = 3/4 .
--   $$
--
--   One such channel has Kraus operators $A_0 = \tfrac{1}{\sqrt{12}}\bigl(3|00\rangle\langle 0| + |01\rangle\langle 1| + |10\rangle\langle 1| + |11\rangle\langle 0|\bigr)$ and $A_1 = \tfrac{1}{\sqrt{12}}\bigl(3|11\rangle\langle 1| + |01\rangle\langle 0| + |10\rangle\langle 0| + |00\rangle\langle 1|\bigr)$.
-- source:
--   Molina–Vidick–Watrous, Optimal counterfeiting attacks and generalizations for Wiesner's quantum money, https://arxiv.org/abs/1202.4010

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS
import Definitions.hex_1b.hex_02.Def_CityQMoney

namespace CityQMoney

open scoped BigOperators Matrix ComplexOrder
open CityPRS

/-- **Wiesner money: an optimal attack** (Molina–Vidick–Watrous, TQC 2012, arXiv:1202.4010).
For single-qubit Wiesner money there is a counterfeiter with success probability exactly
`3/4`, so the bound `wiesner_bound` is tight at `n = 1`. One such channel has Kraus operators
`A₀ = (3|00⟩⟨0| + |01⟩⟨1| + |10⟩⟨1| + |11⟩⟨0|)/√12` and
`A₁ = (3|11⟩⟨1| + |01⟩⟨0| + |10⟩⟨0| + |00⟩⟨1|)/√12`. -/
theorem wiesner_attack :
    ∃ Φ : Channel (Fin 1 → Bool) ((Fin 1 → Bool) × (Fin 1 → Bool)),
      Φ.IsValid ∧ wiesnerAdv Φ = 3 / 4 := by
  sorry

end CityQMoney
