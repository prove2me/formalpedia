-- Prove2me | Theorems.hex_e8.hex_76.Thm_ConstOverheadCompile_Main_Supplement_phase_halving_four_T
-- name    : ConstOverheadCompile.Main.Supplement.phase_halving_four_T
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-06T20:54:30.745099+00:00
-- url     : https://prove2.me/theorems/e876a3c4-cc6f-5a93-9389-633672cdab76
-- title:
--   Proposition 16 companion, p. 18 — four paid T gates and one rotation call
-- statement:
--   One template works for every $\theta$. On every execution branch it uses exactly one supplied $R(2\theta)$ call and at most four additional T gates. Cliffords, computational measurements and feed-forward are available. After any extra scratch is discarded, the output on the four original wires equals the published phase-halving circuit on every input with the fourth wire initialized to zero, including inputs entangled with a reference. In particular this preserves the catalyst action of Proposition 16 and checks the clean fourth output.
-- source:
--   Zhang, Tan, Kothari, Gosset and Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/397.pdf Appendix B, pp. 17–18, Eq. (71) and the final paragraph on p. 18. Temporary logical AND [Gid18, Fig. 3].

import Mathlib
import Definitions.hex_40.hex_e3.Def_ConstOverheadCompile_Main_Supplement_HalvingQuery

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

theorem phase_halving_four_T :
    ∃ (a : ℕ) (P : HalvingQuery (4 + a)), P.budget 1 4 ∧
      ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
        AdaptiveCircuit.dataChannelRef (n := 4) (a := a) (P.run θ) m (zeroLast ρ) =
          (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ) := by sorry

end ConstOverheadCompile.Main.Supplement
