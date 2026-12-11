-- Prove2me | Theorems.hex_ed.hex_89.Thm_MFInterchange_collective_su_kernel
-- name    : MFInterchange.collective_su_kernel
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T04:08:31.586706+00:00
-- url     : https://prove2.me/theorems/ed8982a3-094c-5b2c-bbb8-2686a0f30caf
-- title:
--   Kernel of the collective qudit Davies generator (Lemma F.1, first clause)
-- statement:
--   For the complete mean-field interchange model with n and d at least two, positive inverse temperature and an arbitrary normalized Gell–Mann family, the kernel of the collective Davies generator is exactly the commutant of the physical tensor-power SU(d) action.
-- source:
--   On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥ 3, arXiv:2610.01987v2, Lemma F.1 (kernel clause).

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

theorem collective_su_kernel (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ) (hβ : 0 < β) :
    LinearMap.ker (LSU G β n) = commSU d n := by sorry

end MFInterchange
