-- Prove2me | Theorems.hex_f0.hex_6c.Thm_CovariantLearning_proposition_20
-- name    : CovariantLearning.proposition_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:29.787343+00:00
-- url     : https://prove2.me/theorems/f06ce5bc-abdb-5530-93df-10d3cf2fcf0b
-- title:
--   Proposition 20 — coherent occupation encoder: ϵ-accurate circuit for B_{t,q} with O((t+q) polylog((t+q+2)/ϵ)) gates
-- statement:
--   **Proposition 20** (coherent occupation encoder), arXiv:2609.39280v1, p. 47. For every fixed finite universal gate set there are `C, c > 0` such that for all `t, q` and `0 < ϵ < 1/2` some circuit `B̃_{t,q}` (on the `t` input registers, the `q` occupation registers and clean work wires) has `‖B̃_{t,q} - B_{t,q}‖_{op, Sym^t(ℂ^q)} ≤ ϵ` and at most `C (t + q) (log((t + q + 2)/ϵ))^c` gates; the ideal map returns every register other than the occupation output to zero.
--
--   Differences from the source:
--   - encoding: gate complexity with no computational model fixed → circuits of one- and two-qubit gates over any finite universal gate set gs (constants depend on gs), ⌈log₂ d⌉-qubit binary registers, clean ancillas, final computational-basis measurement, NAND post-processing counted, fixed-point outputs; reason: the paper fixes no model; the standard model changes only constants and polynomial factors
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - reading: "a fixed universal gate set" → the same fixed finite universal gate set as Theorem 18; reason: declared in BRIEF.json; Theorem 18 uses this encoder over the finite gate set
-- source:
--   arXiv:2609.39280v1, Proposition 20, p. 47

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits
import Definitions.hex_d5.hex_ee.Def_CovariantLearning_HayashiImpl

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Proposition 20** (coherent occupation encoder), arXiv:2609.39280v1, p. 47. For every fixed
finite universal gate set there are `C, c > 0` such that for all `t, q` and `0 < ϵ < 1/2` some
circuit `B̃_{t,q}` (on the `t` input registers, the `q` occupation registers and clean work wires)
has `‖B̃_{t,q} - B_{t,q}‖_{op, Sym^t(ℂ^q)} ≤ ϵ` and at most `C (t + q) (log((t + q + 2)/ϵ))^c` gates;
the ideal map returns every register other than the occupation output to zero. -/
theorem proposition_20 (gs : Set Gate) (hgs : IsFiniteUniversal gs) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t q : ℕ, ∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 / 2 →
      ∃ (a : ℕ) (circ : List (GateApp ((Fin t × Fin (Nat.clog 2 q)) ⊕ Fin a))),
        OverGates gs circ ∧
        (circ.length : ℝ) ≤ C * (t + q) * Real.log ((t + q + 2) / ϵ) ^ c ∧
        opNorm ((circU circ * encMat (withAnc (Wa := Fin a) (quditsEnc t q)) -
          occEncoderIdeal t q a) * symProj t q) ≤ ϵ := by sorry

end CovariantLearning
