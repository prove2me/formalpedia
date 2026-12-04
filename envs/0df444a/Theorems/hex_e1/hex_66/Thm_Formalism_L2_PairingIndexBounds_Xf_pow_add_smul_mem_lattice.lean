-- Prove2me | Theorems.hex_e1.hex_66.Thm_Formalism_L2_PairingIndexBounds_Xf_pow_add_smul_mem_lattice
-- name    : Formalism.L2.PairingIndexBounds.Xf.pow_add_smul_mem_lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:07:58.020946+00:00
-- url     : https://prove2.me/theorems/e1666270-b73e-5077-9e1e-d85a8b836deb
-- title:
--   Xf: pow add smul mem lattice
-- statement:
--   The Xf construction uses the pow add smul mem lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L99-L103

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.PairingIndexBounds.Xf.pow_add_smul_mem_lattice {T : Tor D} {p : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {x : VC D N N'} {k j : ℕ}
    (hx : (p ^ k : ℕ) • x ∈ La D T L L') : (p ^ (k + j) : ℕ) • x ∈ La D T L L' := by sorry
