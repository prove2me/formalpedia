-- Prove2me | Theorems.hex_f0.hex_24.Thm_LindbladStructLearn_Mach_A1_outerLoop_reach
-- name    : LindbladStructLearn.Mach.A1.outerLoop_reach
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T02:43:30.829038+00:00
-- url     : https://prove2.me/theorems/f024aae7-3dd0-5fbb-bedc-b1c228c73aa4
-- title:
--   Sampling rounds: reachable states
-- statement:
--   Let $s$ be a state at the sampling loop (pc $71$) with no output, $p_0=n$, $r_0=0$ and at least $r$ rounds remaining. Then every configuration reachable in $N+r(18n+7)$ steps is reachable in $N$ steps from the state `iterOuter r G s` after the $r$ rounds, for some round data $G$.
--
--   **Formalization Note** This is an auxiliary verification lemma for the learner program `prog k` defined in `Definitions.Def_LindbladStructLearn_Alg1Learner` (the witness for Lemma 2.10). States are learner-machine configurations `MState`; `ptrs`, `regs`, `intMem`, `core.mem` are its pointer registers, real registers, integer memory and real memory.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358 (held version, sha256 0af12079…2eb52e), Algorithm 1 (p.17) and Lemma 2.10 (p.18). Auxiliary lemma in the verification of the learner program `prog k` for Lemma 2.10.

import Mathlib
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
import Definitions.hex_f9.hex_c1.Def_LindbladStructLearn_Admissible
import Definitions.hex_05.hex_2b.Def_LindbladStructLearn_Reach
import Definitions.hex_54.hex_e8.Def_LindbladStructLearn_mass
import Definitions.hex_ef.hex_86.Def_LindbladStructLearn_Halted
import Definitions.hex_22.hex_fb.Def_LindbladStructLearn_decode
import Definitions.hex_5e.hex_0a.Def_LindbladStructLearn_alg1Input
import Definitions.hex_d5.hex_51.Def_LindbladStructLearn_IsChannel
import Definitions.hex_32.hex_65.Def_LindbladStructLearn_locFourier
import Definitions.hex_7c.hex_c8.Def_LindbladStructLearn_pairSupport
import Definitions.hex_3b.hex_85.Def_LindbladStructLearn_alg1Sample
import Definitions.hex_3a.hex_46.Def_LindbladStructLearn_Alg1Learner

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
theorem outerLoop_reach {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)} (k N : ℕ) (x : MState) : ∀ (r : ℕ) (s : MState),
    s.output = none → s.core.ptrs 0 = n → s.core.regs 0 = 0 → s.core.ptrs 3 + r ≤ s.core.ptrs 1 →
    Reach (prog k) n evo (N + r * (18 * n + 7)) (setpc s 71) x →
      ∃ G : Fin r → Rd n, Reach (prog k) n evo N (setpc (iterOuter r G s) 71) x := by sorry
end LindbladStructLearn.Mach.A1
