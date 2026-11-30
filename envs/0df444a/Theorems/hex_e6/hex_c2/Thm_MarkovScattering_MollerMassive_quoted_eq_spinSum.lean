-- Prove2me | Theorems.hex_e6.hex_c2.Thm_MarkovScattering_MollerMassive_quoted_eq_spinSum
-- name    : MarkovScattering.MollerMassive.quoted_eq_spinSum
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:26:09.89594+00:00
-- url     : https://prove2.me/theorems/e6c24482-17f7-590e-aa8d-ec916117ee47
-- title:
--   Agreement with the massive Møller center-of-mass spin average
-- statement:
--   For $p>0$ and $0<θ<π$, the quoted massive Møller spin average equals the sum over the supplied helicity table evaluated at the center-of-mass channel return odds and word ratio.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/MollerMassive.lean#L185-L211

import Definitions.hex_a9.hex_16.Def_MarkovScattering_MollerHelicityTable
open MarkovScattering.MollerMassive MarkovScattering.MollerObservables

theorem MarkovScattering.MollerMassive.quoted_eq_spinSum {p m θ : ℝ} (hp : 0 < p) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    quotedSpin (cmS p m) (cmT p θ) (cmU p θ) m =
      spinSum (m ^ 2 / p ^ 2) (returnOdds (-cmT p θ) (-cmU p θ)) (wordRatio (-cmT p θ) (-cmU p θ)) := by sorry
