-- Prove2me | Theorems.hex_e1.hex_ab.Thm_FermionicQC_majorana_universal_eq26
-- name    : FermionicQC.majorana_universal_eq26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:29.615853+00:00
-- url     : https://prove2.me/theorems/e1ab3095-fbe3-5501-8f0b-a56ff920cf95
-- title:
--   Sec. 6, Eq. (26) (p. 12) — Eq. (26): universality of the Majorana gates exp(π/8 c₀c₁), exp(iπ/4 c₀c₁c₂c₃)
-- statement:
--   The Majorana gates $\exp(\tfrac\pi8c_0c_1)$ (on two Majorana fermions) and $\exp(\tfrac{i\pi}4c_0c_1c_2c_3)$ (on four), applied to distinct Majorana sites $X\{\{j_0,\dots\}\}$ (substituting $c_{j_r}$ for $c_r$), are universal for parity-preserving unitaries up to phase factors: every parity-preserving unitary on $m$ LFMs is approximated to any precision by a circuit of such applications on the $2(m+a)$ Majorana fermions of $m+a$ LFMs, the $a$ ancilla LFMs starting and ending in $|0\rangle$.
--
--   Differences from the source:
--   - reading: 'universal set' (pp. 4-8) → IsUniversalParity: every parity-preserving unitary on m LFMs, every ε > 0: some circuit of gate applications on m + a modes, ancillas |0⟩ padded on the right and returned to |0⟩, approximates U up to a global phase e^{iθ} within ε‖ξ‖ for all ξ; reason: the paper's notion (p. 4: 'to any given precision, using ancillas'; p. 5: gates up to overall phase factors; only parity-preserving operators are physical)
--   - encoding: Majorana gate on 2q Majorana fermions → an operator on q LFMs applied by the substitution c_r ↦ c_{j_r} (a_r = (c_{2r} + i c_{2r+1})/2); reason: the paper's definition of X{{j_0, …}} (p. 12)
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 6, Eq. (26) (p. 12)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_96.hex_1b.Def_FermionicQC_Majorana

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 6, Eq. (26) (p. 12).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 6, Eq. (26)** (p. 12; goal). The Majorana gates `exp(π/8 c_0c_1)` (two Majorana fermions) and
`exp(iπ/4 c_0c_1c_2c_3)` (four Majorana fermions), applied to distinct Majorana sites, are universal for
parity-preserving unitaries up to phase factors (any precision, ancilla LFMs in `|0⟩` returned to `|0⟩`). -/
theorem majorana_universal_eq26 : IsUniversalParity (majApps gates26) := by sorry

end FermionicQC
