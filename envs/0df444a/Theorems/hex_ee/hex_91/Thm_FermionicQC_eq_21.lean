-- Prove2me | Theorems.hex_ee.hex_91.Thm_FermionicQC_eq_21
-- name    : FermionicQC.eq_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:52.052875+00:00
-- url     : https://prove2.me/theorems/ee911344-14a0-58ef-902f-3a303b82ca5d
-- title:
--   Sec. 5, Eq. (21) (p. 10) — Eq. (21): prefix parities yⱼ = Σ_{s∈L(j)} xₛ, |L(j)| ≤ ⌈log₂ m⌉
-- statement:
--   For every $n$ and $j<m$: $y_j=\sum_{s=0}^{j-1}n_s=\sum_{s\in L(j)}x_s\pmod2$, where $L(j)$ is the set of Eq. (21); every $s\in L(j)$ satisfies $s<j$, and $L(j)$ has at most $\lceil\log_2m\rceil$ elements.
--
--   Differences from the source:
--   - generalization: y_j is a sum of O(log m) numbers x_s → |L(j)| ≤ ⌈log₂ m⌉, and s < j for s ∈ L(j); reason: an explicit bound implies O(log m); s < j is implicit in the paper (the x_s used lie below j)
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 5, Eq. (21) (p. 10)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_d4.hex_7e.Def_FermionicQC_Encodings

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 5, Eq. (21) (p. 10).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 5, Eq. (21)** (p. 10; `O(log m)` made explicit). `y_j = ∑_{s=0}^{j-1} n_s = ∑_{s ∈ L(j)} x_s (mod 2)`,
where every `s ∈ L(j)` is `< j` and `L(j)` has at most `⌈log₂ m⌉` elements. -/
theorem eq_21 (m : ℕ) (n : Qubits m) (j : Fin m) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin m => s < j), n s =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val ∈ bkL j.val), bkCode m n s ∧
    (∀ s ∈ bkL j.val, s < j.val) ∧ (bkL j.val).ncard ≤ Nat.clog 2 m := by sorry

end FermionicQC
